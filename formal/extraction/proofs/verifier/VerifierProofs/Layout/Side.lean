import VerifierProofs.Layout.Form
import VerifierProofs.Layout.Counts
import VerifierProofs.Layout.Stack
import VerifierProofs.Bus.Clone
import VerifierProofs.Bus.Forms

/-!
# The bus blocks

`bus_block` and `table_side_blocks` against the statement's `busBlocks`: a block per flushed
tuple of each table on the push and the pull side, and a block per count column.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM LeanVM.Parameters LeanVM.Semantics
open LeanVM.Protocol.Verifier
open Keccak256Proofs (bind_of_eq)
open verifier

namespace VerifierProofs.Layout

open VerifierProofs.Bus (FormRep BlockRep)

/-- `s.to_vec()`, for a `Clone` that relates what it returns to its argument by `P`. -/
theorem to_vec_rel {T : Type} (inst : core.clone.Clone T) (P : T → T → Prop)
    (hc : ∀ x, ∃ y, inst.clone x = ok y ∧ P x y) (s : Slice T) :
    ∃ r : Slice T, alloc.slice.Slice.to_vec inst s = ok (r : alloc.vec.Vec T) ∧
      List.Forall₂ P s.val r.val := by
  obtain ⟨l', hl', hP⟩ := Bus.mapM_rel inst.clone P hc s.val
  have hlen : ((Slice.new T).val ++ l').length ≤ Usize.max := by
    have := s.property
    have := hP.length_eq
    simp only [Slice.new_val, List.nil_append]
    omega
  have hext : rust_primitives.sequence.seq_extend inst (Slice.new T) s =
      ok (Slice.from ((Slice.new T).val ++ l') hlen) := by
    simp only [rust_primitives.sequence.seq_extend]
    split
    · rename_i cloned heq
      rw [hl', RustM.match.ok] at heq
      cases heq
      simp only [hlen, ↓reduceDIte]
      rfl
    · rename_i heq; rw [hl', RustM.match.ok] at heq; cases heq
    · rename_i heq; rw [hl', RustM.match.ok] at heq; cases heq
  refine ⟨_, (bind_of_eq (v := Slice.new T) rfl _).trans ((bind_of_eq hext _).trans rfl), ?_⟩
  rw [Keccak256Proofs.slice_from_val]
  simpa using hP

theorem forall₂_rel_trans {α β : Type} {P : α → α → Prop} {R R' : α → β → Prop}
    (h : ∀ x y b, P x y → R x b → R' y b) :
    ∀ {l l' : List α} {u : List β}, List.Forall₂ P l l' → List.Forall₂ R l u →
      List.Forall₂ R' l' u
  | _, _, _, .nil, .nil => .nil
  | _, _, _, .cons hp hps, .cons hr hrs => .cons (h _ _ _ hp hr) (forall₂_rel_trans h hps hrs)

/-- What a block made from a tuple of forms holds: the sizes and the owner given, and
coordinates standing for the tuple's. -/
def SideRel (height : Std.Usize) (rows : Std.U64) (owner : Std.Usize) (width : ℕ)
    (b : layout.BusBlock) (F : List Form) : Prop :=
  b.log_rows = height ∧ b.rows = rows ∧ b.owner = owner ∧
    List.Forall₂ (FormRep width) b.coordinates.val F

/-- **`bus_block`**: a block of the sizes and the owner given, its coordinates clones of the
forms. -/
theorem bus_block_spec (height : Std.Usize) (rows : Std.U64) (coordinates : Slice layout.Form)
    (owner : Std.Usize) (width : ℕ) (F : List Form)
    (h : List.Forall₂ (FormRep width) coordinates.val F) :
    ∃ b, layout.bus_block height rows coordinates owner = ok b ∧
      SideRel height rows owner width b F := by
  obtain ⟨v, hv, hP⟩ := to_vec_rel layout.Form.Insts.CoreCloneClone
    (fun f f' ↦ ∀ width F, FormRep width f F → FormRep width f' F)
    (Bus.FormRep.clone form_ops) coordinates
  exact ⟨{ log_rows := height, rows := rows, coordinates := v, owner := owner },
    (bind_of_eq hv _).trans rfl, rfl, rfl, rfl,
    forall₂_rel_trans (fun _ _ _ hp hr ↦ hp _ _ hr) hP h⟩

theorem forall₂_snoc {α β : Type} {R : α → β → Prop} {l : List α} {u : List β} {a : α} {b : β}
    (h : List.Forall₂ R l u) (hab : R a b) : List.Forall₂ R (l ++ [a]) (u ++ [b]) :=
  List.rel_append h (.cons hab .nil)

/-- **`table_side_blocks`' push loop**: a block per tuple the table pushes. -/
theorem push_blocks (ts : Slice layout.Table) (t : Std.Usize) (tb : layout.Table)
    (htb : ts.val[t.val]? = some tb) (height : Std.Usize) (rows : Std.U64) (owner : Std.Usize)
    (acc : alloc.vec.Vec layout.BusBlock) (width : ℕ) (Fs : List (List Form))
    (hF : TuplesRep width tb.flushes.push.val Fs)
    (hroom : acc.length + tb.flushes.push.length < Usize.max) :
    ∃ r, layout.table_side_blocks_loop0_loop0
        { start := 0#usize, «end» := Slice.len tb.flushes.push } ts acc t height rows owner =
          ok r ∧
      ∃ bs, r.val = acc.val ++ bs ∧ List.Forall₂ (SideRel height rows owner width) bs Fs := by
  have hlenF : Fs.length = tb.flushes.push.val.length := hF.length_eq.symm
  have ht : t.val < ts.length := (List.getElem?_eq_some_iff.mp htb).1
  obtain ⟨tb', htb', htb'v⟩ := Library.slice_index ts t ht
  rw [show tb' = tb from Option.some.inj (htb'v.symm.trans htb)] at htb'
  unfold layout.table_side_blocks_loop0_loop0
  refine Loops.range_loop _ (Slice.len tb.flushes.push)
    (fun i (a : alloc.vec.Vec layout.BusBlock) ↦ ∃ bs, a.val = acc.val ++ bs ∧
      List.Forall₂ (SideRel height rows owner width) bs (Fs.take i)) _ ?_ ?_
    0#usize acc (by scalar_tac) ⟨[], by simp, by simp⟩
  · rintro i a hi ⟨bs, ha, hbs⟩
    refine ⟨a, (bind_of_eq (Keccak256Proofs.range_next_ge i _ (by omega)) _).trans rfl, bs, ha, ?_⟩
    rwa [List.take_of_length_le (by
      have : (Slice.len tb.flushes.push).val = tb.flushes.push.val.length := by simp
      omega)] at hbs
  · rintro i a hi ⟨bs, ha, hbs⟩
    obtain ⟨i', hi', hnext⟩ := Keccak256Proofs.range_next_lt i (Slice.len tb.flushes.push) hi
    have hi_lt : i.val < tb.flushes.push.val.length := by simpa using hi
    obtain ⟨v, hv, hvv⟩ := Library.vec_index tb.flushes.push i hi_lt
    obtain ⟨F, hFi, hrep⟩ := Bus.forall₂_at hF hvv
    obtain ⟨b, hb, hbrel⟩ := bus_block_spec height rows v owner width F hrep
    have hbslen : bs.length = i.val := by
      have := hbs.length_eq
      rw [List.length_take] at this
      omega
    have hroom' : acc.val.length + tb.flushes.push.val.length < Usize.max := hroom
    obtain ⟨a', hpush, ha'⟩ := Loops.vec_push a b (by
      show a.val.length < _
      rw [ha, List.length_append]
      omega)
    refine ⟨i', a', hi', ?_, bs ++ [b], by rw [ha', ha, List.append_assoc], ?_⟩
    · unfold layout.table_side_blocks_loop0_loop0.body
      exact (bind_of_eq hnext _).trans ((bind_of_eq htb' _).trans ((bind_of_eq hv _).trans
        ((bind_of_eq (Library.vec_deref v) _).trans ((bind_of_eq hb _).trans
        ((bind_of_eq hpush _).trans rfl)))))
    · rw [hi', take_succ_of_getElem? _ _ _ hFi]
      exact forall₂_snoc hbs hbrel

/-- **`table_side_blocks`' pull loop**: a block per tuple the table pulls. -/
theorem pull_blocks (ts : Slice layout.Table) (t : Std.Usize) (tb : layout.Table)
    (htb : ts.val[t.val]? = some tb) (height : Std.Usize) (rows : Std.U64) (owner : Std.Usize)
    (acc : alloc.vec.Vec layout.BusBlock) (width : ℕ) (Fs : List (List Form))
    (hF : TuplesRep width tb.flushes.pull.val Fs)
    (hroom : acc.length + tb.flushes.pull.length < Usize.max) :
    ∃ r, layout.table_side_blocks_loop0_loop1
        { start := 0#usize, «end» := Slice.len tb.flushes.pull } ts acc t height rows owner =
          ok r ∧
      ∃ bs, r.val = acc.val ++ bs ∧ List.Forall₂ (SideRel height rows owner width) bs Fs := by
  have hlenF : Fs.length = tb.flushes.pull.val.length := hF.length_eq.symm
  have ht : t.val < ts.length := (List.getElem?_eq_some_iff.mp htb).1
  obtain ⟨tb', htb', htb'v⟩ := Library.slice_index ts t ht
  rw [show tb' = tb from Option.some.inj (htb'v.symm.trans htb)] at htb'
  unfold layout.table_side_blocks_loop0_loop1
  refine Loops.range_loop _ (Slice.len tb.flushes.pull)
    (fun i (a : alloc.vec.Vec layout.BusBlock) ↦ ∃ bs, a.val = acc.val ++ bs ∧
      List.Forall₂ (SideRel height rows owner width) bs (Fs.take i)) _ ?_ ?_
    0#usize acc (by scalar_tac) ⟨[], by simp, by simp⟩
  · rintro i a hi ⟨bs, ha, hbs⟩
    refine ⟨a, (bind_of_eq (Keccak256Proofs.range_next_ge i _ (by omega)) _).trans rfl, bs, ha, ?_⟩
    rwa [List.take_of_length_le (by
      have : (Slice.len tb.flushes.pull).val = tb.flushes.pull.val.length := by simp
      omega)] at hbs
  · rintro i a hi ⟨bs, ha, hbs⟩
    obtain ⟨i', hi', hnext⟩ := Keccak256Proofs.range_next_lt i (Slice.len tb.flushes.pull) hi
    have hi_lt : i.val < tb.flushes.pull.val.length := by simpa using hi
    obtain ⟨v, hv, hvv⟩ := Library.vec_index tb.flushes.pull i hi_lt
    obtain ⟨F, hFi, hrep⟩ := Bus.forall₂_at hF hvv
    obtain ⟨b, hb, hbrel⟩ := bus_block_spec height rows v owner width F hrep
    have hbslen : bs.length = i.val := by
      have := hbs.length_eq
      rw [List.length_take] at this
      omega
    have hroom' : acc.val.length + tb.flushes.pull.val.length < Usize.max := hroom
    obtain ⟨a', hpush, ha'⟩ := Loops.vec_push a b (by
      show a.val.length < _
      rw [ha, List.length_append]
      omega)
    refine ⟨i', a', hi', ?_, bs ++ [b], by rw [ha', ha, List.append_assoc], ?_⟩
    · unfold layout.table_side_blocks_loop0_loop1.body
      exact (bind_of_eq hnext _).trans ((bind_of_eq htb' _).trans ((bind_of_eq hv _).trans
        ((bind_of_eq (Library.vec_deref v) _).trans ((bind_of_eq hb _).trans
        ((bind_of_eq hpush _).trans rfl)))))
    · rw [hi', take_succ_of_getElem? _ _ _ hFi]
      exact forall₂_snoc hbs hbrel

/-- **`table_side_blocks`' count loop**: a block per count column, its one coordinate the
column. -/
theorem count_blocks (height : Std.Usize) (rows : Std.U64) (owner : Std.Usize)
    (counts : alloc.vec.Vec Std.Usize) (acc : alloc.vec.Vec layout.BusBlock) (width : ℕ)
    (hc : ∀ c ∈ counts.val, c.val < width) (hroom : acc.length + counts.length < Usize.max) :
    ∃ r, layout.table_side_blocks_loop0_loop2 { start := 0#usize, «end» := Slice.len counts } acc
        height rows owner counts = ok r ∧
      ∃ bs, r.val = acc.val ++ bs ∧ List.Forall₂ (SideRel height rows owner width) bs
        (counts.val.map fun c ↦ [Form.col c.val]) := by
  unfold layout.table_side_blocks_loop0_loop2
  refine Loops.range_loop _ (Slice.len counts)
    (fun i (a : alloc.vec.Vec layout.BusBlock) ↦ ∃ bs, a.val = acc.val ++ bs ∧
      List.Forall₂ (SideRel height rows owner width) bs
        ((counts.val.take i).map fun c ↦ [Form.col c.val])) _ ?_ ?_
    0#usize acc (by scalar_tac) ⟨[], by simp, by simp⟩
  · rintro i a hi ⟨bs, ha, hbs⟩
    refine ⟨a, (bind_of_eq (Keccak256Proofs.range_next_ge i _ (by omega)) _).trans rfl, bs, ha, ?_⟩
    rwa [List.take_of_length_le (by simpa using hi.ge)] at hbs
  · rintro i a hi ⟨bs, ha, hbs⟩
    obtain ⟨i', hi', hnext⟩ := Keccak256Proofs.range_next_lt i (Slice.len counts) hi
    have hi_lt : i.val < counts.val.length := by simpa using hi
    obtain ⟨c, hci, hcv⟩ := Library.vec_index counts i hi_lt
    obtain ⟨f, hf, hfrep⟩ := col_spec c width (hc c (List.mem_of_getElem? hcv))
    have hsv : ((Array.make 1#usize [f] : Array layout.Form 1#usize).to_slice).val = [f] := rfl
    obtain ⟨b, hb, hbrel⟩ := bus_block_spec height rows
      (Array.make 1#usize [f] : Array layout.Form 1#usize).to_slice owner width [Form.col c.val]
      (by rw [hsv]; exact .cons hfrep .nil)
    have hbslen : bs.length = i.val := by
      have := hbs.length_eq
      rw [List.length_map, List.length_take] at this
      omega
    have hroom' : acc.val.length + counts.val.length < Usize.max := hroom
    obtain ⟨a', hpush, ha'⟩ := Loops.vec_push a b (by
      show a.val.length < _
      rw [ha, List.length_append]
      omega)
    refine ⟨i', a', hi', ?_, bs ++ [b], by rw [ha', ha, List.append_assoc], ?_⟩
    · unfold layout.table_side_blocks_loop0_loop2.body
      exact (bind_of_eq hnext _).trans ((bind_of_eq hci _).trans ((bind_of_eq hf _).trans
        ((bind_of_eq (v := (Array.make 1#usize [f] : Array layout.Form 1#usize).to_slice) rfl
          _).trans ((bind_of_eq hb _).trans ((bind_of_eq hpush _).trans rfl)))))
    · rw [hi', take_succ_of_getElem? _ _ _ hcv, List.map_append]
      exact forall₂_snoc hbs hbrel

/-! ## `table_side_blocks` -/

theorem SideRel.block {height : Std.Usize} {rows : Std.U64} {owner : Std.Usize} {T : Table}
    (hT : T ∈ tables) (hown : owner.val = T.opcode) {b : layout.BusBlock} {F : List Form}
    (h : SideRel height rows owner T.width b F) :
    BlockRep b ⟨height.val, rows.val, F, T.opcode⟩ where
  logRows := by rw [h.1]
  rows := by rw [h.2.1]
  owner := by rw [h.2.2.1]; exact hown.symm
  coordinates := by
    show List.Forall₂ (FormRep (tables.getD T.opcode default).width) _ _
    rw [List.getD_eq_getElem?_getD, tables_opcode T hT]
    exact h.2.2.2

theorem flatMap_length_le {α β : Type} (f : α → List β) (k : ℕ) :
    ∀ l : List α, (∀ x ∈ l, (f x).length ≤ k) → (l.flatMap f).length ≤ l.length * k
  | [], _ => by simp
  | x :: l, h => by
    have h1 := h x List.mem_cons_self
    have h2 := flatMap_length_le f k l fun y hy ↦ h y (List.mem_cons_of_mem _ hy)
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul]
    omega

/-- The tuples each of the statement's tables pushes and pulls, and its count columns, by
their numbers. -/
theorem flushes_lengths : tables.map (fun T ↦
    (T.flushes.push.length, T.flushes.pull.length, T.countColumns.length)) =
      [(5, 5, 4), (5, 5, 4), (3, 3, 2), (5, 5, 4), (5, 5, 4), (32, 32, 31)] := by
  decide +kernel

theorem flushes_le {T : Table} (hT : T ∈ tables) :
    T.flushes.push.length ≤ 32 ∧ T.flushes.pull.length ≤ 32 ∧ T.countColumns.length ≤ 32 := by
  have hmem : (T.flushes.push.length, T.flushes.pull.length, T.countColumns.length) ∈
      tables.map (fun T ↦ (T.flushes.push.length, T.flushes.pull.length, T.countColumns.length)) :=
    List.mem_map_of_mem hT
  rw [flushes_lengths] at hmem
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hmem
  omega

/-- The statement's rows of `busBlocks`: each table with its log-height and its rows. -/
def sideRows (H N : List ℕ) : List (Table × ℕ × ℕ) := List.zip tables (List.zip H N)

/-- A side of the first few tables has few blocks. -/
theorem side_length_le (H N : List ℕ) (f : Table × ℕ × ℕ → List BusBlock)
    (hf : ∀ x, x.1 ∈ tables → (f x).length ≤ 32) (i : ℕ) :
    (((sideRows H N).take i).flatMap f).length ≤ 192 := by
  refine (flatMap_length_le f 32 _ fun x hx ↦ hf x (List.of_mem_zip (List.mem_of_mem_take hx)).1).trans
    ?_
  have h6 : ((sideRows H N).take i).length ≤ 6 := by
    unfold sideRows
    rw [List.length_take, List.length_zip]
    have : tables.length = 6 := rfl
    omega
  exact (Nat.mul_le_mul_right 32 h6).trans (by decide)

/-- **`table_side_blocks`**: the statement's `busBlocks`, side by side. -/
theorem table_side_blocks_spec (ts : Slice layout.Table) (heights : Slice Std.Usize)
    (rows : Slice Std.U64) (hts : List.Forall₂ TableFull ts.val tables)
    (hh : heights.length = 6) (hr : rows.length = 6) :
    ∃ push pull count, layout.table_side_blocks ts heights rows = ok (push, pull, count) ∧
      List.Forall₂ BlockRep push.val
        (busBlocks (heights.val.map (·.val)) (rows.val.map (·.val))).1 ∧
      List.Forall₂ BlockRep pull.val
        (busBlocks (heights.val.map (·.val)) (rows.val.map (·.val))).2.1 ∧
      List.Forall₂ BlockRep count.val
        (busBlocks (heights.val.map (·.val)) (rows.val.map (·.val))).2.2 := by
  have hh' : heights.val.length = 6 := hh
  have hr' : rows.val.length = 6 := hr
  have htslen : ts.val.length = 6 := hts.length_eq
  let fP : Table × ℕ × ℕ → List BusBlock :=
    fun x ↦ x.1.flushes.push.map fun c ↦ ⟨x.2.1, x.2.2, c, x.1.opcode⟩
  let fQ : Table × ℕ × ℕ → List BusBlock :=
    fun x ↦ x.1.flushes.pull.map fun c ↦ ⟨x.2.1, x.2.2, c, x.1.opcode⟩
  let fC : Table × ℕ × ℕ → List BusBlock :=
    fun x ↦ x.1.countColumns.map fun l ↦ ⟨x.2.1, x.2.2, [Form.col l], x.1.opcode⟩
  let Z := sideRows (heights.val.map (·.val)) (rows.val.map (·.val))
  have hZlen : Z.length = 6 := by
    show (List.zip tables (List.zip _ _)).length = 6
    rw [List.length_zip, List.length_zip, List.length_map, List.length_map, hh', hr']
    rfl
  have hPle := side_length_le (heights.val.map (·.val)) (rows.val.map (·.val)) fP
    (fun x hx ↦ by rw [List.length_map]; exact (flushes_le hx).1)
  have hQle := side_length_le (heights.val.map (·.val)) (rows.val.map (·.val)) fQ
    (fun x hx ↦ by rw [List.length_map]; exact (flushes_le hx).2.1)
  have hCle := side_length_le (heights.val.map (·.val)) (rows.val.map (·.val)) fC
    (fun x hx ↦ by rw [List.length_map]; exact (flushes_le hx).2.2)
  obtain ⟨v0, hv0, hv0v⟩ := Loops.vec_new layout.BusBlock
  obtain ⟨e, he, hev⟩ : ∃ e : Std.Usize, (do
      let i2 ← core.Usize.Insts.CoreCmpOrd.min (Slice.len ts) (Slice.len heights)
      core.Usize.Insts.CoreCmpOrd.min i2 (Slice.len rows)) = ok e ∧ e.val = 6 := by
    refine ⟨_, (bind_of_eq (Keccak256Proofs.Hasher.usize_min _ _) _).trans
      (Keccak256Proofs.Hasher.usize_min _ _), ?_⟩
    have h1 : (Slice.len ts).val = 6 := by simp [htslen]
    have h2 : (Slice.len heights).val = 6 := by simp [hh']
    have h3 : (Slice.len rows).val = 6 := by simp [hr']
    split_ifs <;> omega
  suffices main : ∃ r, layout.table_side_blocks_loop0 { start := 0#usize, «end» := e } ts heights
      rows v0 v0 v0 = ok r ∧ List.Forall₂ BlockRep r.1.val (Z.flatMap fP) ∧
        List.Forall₂ BlockRep r.2.1.val (Z.flatMap fQ) ∧
        List.Forall₂ BlockRep r.2.2.val (Z.flatMap fC) by
    obtain ⟨⟨push, pull, count⟩, hr, hP, hQ, hC⟩ := main
    refine ⟨push, pull, count, ?_, hP, hQ, hC⟩
    unfold layout.table_side_blocks
    refine (bind_of_eq hv0 _).trans ((bind_of_eq (Library.slice_len ts) _).trans
      ((bind_of_eq (Library.slice_len heights) _).trans ?_))
    refine (bind_of_eq (Keccak256Proofs.Hasher.usize_min _ _) _).trans
      ((bind_of_eq (Library.slice_len rows) _).trans ?_)
    have he' := he
    rw [Keccak256Proofs.Hasher.usize_min, Aeneas.Std.bind_ok] at he'
    exact (bind_of_eq he' _).trans hr
  unfold layout.table_side_blocks_loop0
  refine Loops.range_loop _ e
    (fun i (acc : alloc.vec.Vec layout.BusBlock × alloc.vec.Vec layout.BusBlock ×
        alloc.vec.Vec layout.BusBlock) ↦
      List.Forall₂ BlockRep acc.1.val ((Z.take i).flatMap fP) ∧
      List.Forall₂ BlockRep acc.2.1.val ((Z.take i).flatMap fQ) ∧
      List.Forall₂ BlockRep acc.2.2.val ((Z.take i).flatMap fC)) _ ?_ ?_
    0#usize (v0, v0, v0) (by scalar_tac) (by simp [hv0v])
  · rintro i ⟨p, q, c⟩ hi ⟨hP, hQ, hC⟩
    refine ⟨(p, q, c), (bind_of_eq (Keccak256Proofs.range_next_ge i _ (by omega)) _).trans rfl, ?_⟩
    rw [List.take_of_length_le (by omega)] at hP hQ hC
    exact ⟨hP, hQ, hC⟩
  · rintro i ⟨p, q, c⟩ hi ⟨hP, hQ, hC⟩
    obtain ⟨i', hi', hnext⟩ := Keccak256Proofs.range_next_lt i e hi
    obtain ⟨height, hheight, hheightv⟩ := Library.slice_index heights i (by
      show i.val < heights.val.length
      omega)
    obtain ⟨n, hn, hnv⟩ := Library.slice_index rows i (by
      show i.val < rows.val.length
      omega)
    obtain ⟨t, ht, htv⟩ := Library.slice_index ts i (by
      show i.val < ts.val.length
      omega)
    obtain ⟨T, hT, hfull⟩ := Bus.forall₂_at hts htv
    have hmem : T ∈ tables := List.mem_of_getElem? hT
    obtain ⟨hpl, hql, hcl⟩ := flushes_le hmem
    have hZi : Z[i.val]? = some (T, height.val, n.val) := by
      show (List.zip tables (List.zip _ _))[i.val]? = _
      rw [List.getElem?_zip_eq_some]
      refine ⟨hT, ?_⟩
      rw [List.getElem?_zip_eq_some, List.getElem?_map, List.getElem?_map, hheightv, hnv]
      exact ⟨rfl, rfl⟩
    have hstep : ∀ f : Table × ℕ × ℕ → List BusBlock,
        (Z.take (i.val + 1)).flatMap f = (Z.take i.val).flatMap f ++ f (T, height.val, n.val) := by
      intro f
      rw [take_succ_of_getElem? _ _ _ hZi, List.flatMap_append, List.flatMap_singleton]
    have hPb := hPle (i.val + 1)
    have hQb := hQle (i.val + 1)
    have hCb := hCle (i.val + 1)
    rw [hstep, List.length_append] at hPb hQb hCb
    have hplen := hP.length_eq
    have hqlen := hQ.length_eq
    have hclen := hC.length_eq
    have hpushlen : t.flushes.push.val.length = T.flushes.push.length := hfull.push.length_eq
    have hpulllen : t.flushes.pull.val.length = T.flushes.pull.length := hfull.pull.length_eq
    obtain ⟨p', hp', bsP, hp'v, hbsP⟩ := push_blocks ts i t htv height n t.opcode p T.width
      T.flushes.push hfull.push (by
        show p.val.length + t.flushes.push.val.length < _
        rw [hplen, hpushlen]
        have : (fP (T, height.val, n.val)).length = T.flushes.push.length := List.length_map _
        scalar_tac)
    obtain ⟨q', hq', bsQ, hq'v, hbsQ⟩ := pull_blocks ts i t htv height n t.opcode q T.width
      T.flushes.pull hfull.pull (by
        show q.val.length + t.flushes.pull.val.length < _
        rw [hqlen, hpulllen]
        have : (fQ (T, height.val, n.val)).length = T.flushes.pull.length := List.length_map _
        scalar_tac)
    obtain ⟨counts, hcounts, hcountsv, hcountsw⟩ := count_columns_spec t T hmem hfull.opcode
    have hcountslen : counts.val.length = T.countColumns.length := by
      rw [← hcountsv, List.length_map]
    obtain ⟨c', hc', bsC, hc'v, hbsC⟩ := count_blocks height n t.opcode counts c T.width hcountsw
      (by
        show c.val.length + counts.val.length < _
        rw [hclen, hcountslen]
        have : (fC (T, height.val, n.val)).length = T.countColumns.length := List.length_map _
        scalar_tac)
    refine ⟨i', (p', q', c'), hi', ?_, ?_, ?_, ?_⟩
    · unfold layout.table_side_blocks_loop0.body
      exact (bind_of_eq hnext _).trans ((bind_of_eq hheight _).trans ((bind_of_eq hn _).trans
        ((bind_of_eq ht _).trans ((bind_of_eq (Library.vec_len t.flushes.push) _).trans
        ((bind_of_eq hp' _).trans ((bind_of_eq ht _).trans
        ((bind_of_eq (Library.vec_len t.flushes.pull) _).trans ((bind_of_eq hq' _).trans
        ((bind_of_eq ht _).trans ((bind_of_eq hcounts _).trans
        ((bind_of_eq (Library.vec_len counts) _).trans ((bind_of_eq hc' _).trans rfl))))))))))))
    · show List.Forall₂ BlockRep p'.val _
      rw [hi', hstep, hp'v]
      refine List.rel_append hP ?_
      rw [List.forall₂_map_right_iff]
      exact hbsP.imp fun _ _ h ↦ h.block hmem hfull.opcode
    · show List.Forall₂ BlockRep q'.val _
      rw [hi', hstep, hq'v]
      refine List.rel_append hQ ?_
      rw [List.forall₂_map_right_iff]
      exact hbsQ.imp fun _ _ h ↦ h.block hmem hfull.opcode
    · show List.Forall₂ BlockRep c'.val _
      rw [hi', hstep, hc'v]
      refine List.rel_append hC ?_
      show List.Forall₂ BlockRep bsC (T.countColumns.map _)
      rw [← hcountsv, List.map_map, List.forall₂_map_right_iff]
      exact (List.forall₂_map_right_iff.mp hbsC).imp fun _ _ h ↦ h.block hmem hfull.opcode

end VerifierProofs.Layout
