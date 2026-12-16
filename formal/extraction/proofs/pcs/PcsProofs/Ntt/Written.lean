import PcsProofs.Ntt.Transform
import PcsProofs.PoolSpec

/-!
# The buffer an encode transforms

`written` builds the buffer on the pool, one item of `ITEM` words a task, each task writing the
words of its item from the message: `cyclic_item` a row-major message repeated, `lane_major_item`
a lane-major message repeated and interleaved. Each is specified by the word at every position.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM LeanVM.Parameters LeanVM.Prover
open stable_pcs

namespace PcsProofs.Ntt

/-! ## Lists of items -/

theorem flatten_length {α : Type} (N : ℕ) (h : ℕ → List α) (hh : ∀ j, (h j).length = N) :
    ∀ m, ((List.range m).map h).flatten.length = m * N
  | 0 => by simp
  | m + 1 => by
    rw [List.range_succ, List.map_append, List.flatten_append, List.length_append,
      flatten_length N h hh m, Nat.add_mul, Nat.one_mul]
    simp [hh]

/-- The word `w` of items of `N` words is the word `w % N` of the item `w / N`. -/
theorem flatten_getElem? {α : Type} (N : ℕ) (h : ℕ → List α) (hh : ∀ j, (h j).length = N) :
    ∀ m w, w < m * N → ((List.range m).map h).flatten[w]? = (h (w / N))[w % N]?
  | 0, w, hw => by omega
  | m + 1, w, hw => by
    have hN : 0 < N := by
      rcases Nat.eq_zero_or_pos N with h0 | h0
      · rw [h0] at hw; omega
      · exact h0
    rw [List.range_succ, List.map_append, List.flatten_append]
    by_cases hlt : w < m * N
    · rw [List.getElem?_append_left (by rw [flatten_length N h hh]; exact hlt)]
      exact flatten_getElem? N h hh m w hlt
    · rw [List.getElem?_append_right (by rw [flatten_length N h hh]; omega),
        flatten_length N h hh]
      obtain ⟨r, rfl⟩ : ∃ r, w = r + m * N := ⟨w - m * N, by omega⟩
      have hr : r < N := by rw [Nat.add_mul, Nat.one_mul] at hw; omega
      rw [Nat.add_sub_cancel, Nat.add_mul_div_right _ _ hN, Nat.add_mul_mod_self_right,
        Nat.div_eq_of_lt hr, Nat.mod_eq_of_lt hr, Nat.zero_add]
      simp

/-! ## Scalars -/

/-- `ITEM` is `4096`. -/
theorem item_eq : ntt.ITEM = ok 4096#usize := by
  unfold ntt.ITEM
  have hb : (12#i32).toNat < System.Platform.numBits := by
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide
  have : (1#usize <<< 12#i32) ⦃ z => z.val = 4096 ⦄ := by
    step*
    rw [z_post]
    have : (4096 : ℕ) < Usize.size := by scalar_tac
    exact Nat.mod_eq_of_lt this
  obtain ⟨c, hc, hv⟩ := WP.spec_imp_exists this
  rw [hc]
  have : c = 4096#usize := by scalar_tac
  rw [this]

/-- `a.div_ceil(b)`: the least count of `b`s that covers `a`. -/
theorem div_ceil_spec (a b : Std.Usize) (hb : 0 < b.val) (hfit : a.val + b.val ≤ Usize.max) :
    ∃ z, core.num.Usize.div_ceil a b = ok z ∧ a.val ≤ z.val * b.val ∧
      z.val * b.val < a.val + b.val := by
  obtain ⟨d, hd, hdv⟩ := VerifierProofs.KeccakGkr.usize_div a b hb
  obtain ⟨r, hr, hrv⟩ := VerifierProofs.KeccakGkr.usize_mod a b hb
  have hdm : d.val * b.val + r.val = a.val := by
    rw [hdv, hrv, Nat.mul_comm]; exact Nat.div_add_mod _ _
  have hrb : r.val < b.val := by rw [hrv]; exact Nat.mod_lt _ hb
  unfold core.num.Usize.div_ceil
  by_cases h0 : r > 0#usize
  · have h0' : 0 < r.val := by scalar_tac
    have hda : d.val ≤ a.val := by rw [hdv]; exact Nat.div_le_self _ _
    obtain ⟨z, hz, hzv⟩ := VerifierProofs.Field.usize_add d 1#usize (by scalar_tac)
    have hzv' : z.val * b.val = d.val * b.val + b.val := by
      rw [hzv]; show (d.val + 1) * _ = _; rw [Nat.add_mul, Nat.one_mul]
    refine ⟨z, ?_, by omega, by omega⟩
    rsteps [hd, hr]
    rw [ite_eq_left h0]
    exact hz
  · have h0' : r.val = 0 := by scalar_tac
    refine ⟨d, ?_, by omega, by omega⟩
    rsteps [hd, hr]
    rw [ite_eq_right h0]

/-! ## `written` -/

/-- **`collect_chunks`** is the first `len` words of the items the pool's tasks return. -/
theorem collect_chunks_spec {T F : Type} {N : Std.Usize}
    (inst : core.ops.function.Fn F Std.Usize (Array T N)) (len : Std.Usize) (fill : F)
    (g : ℕ → Array T N) (hN : 0 < N.val) (hfit : len.val + N.val ≤ Usize.max)
    (h : ∀ i : Std.Usize, i.val * N.val < len.val → inst.call fill i = ok (g i.val)) :
    ∃ v : alloc.vec.Vec T, collect_chunks inst len fill = ok v ∧ v.val.length = len.val ∧
      ∀ w, w < len.val → v.val[w]? = (g (w / N.val)).val[w % N.val]? := by
  obtain ⟨m, hm, hm1, hm2⟩ := div_ceil_spec len N hN hfit
  obtain ⟨v, hv, hvv⟩ := Pool.map_collect_spec inst m fill g fun i hi ↦ h i (by
    have := Nat.mul_le_mul_right N.val (show i.val + 1 ≤ m.val from hi)
    rw [Nat.add_mul, Nat.one_mul] at this
    omega)
  have hgl : ∀ j, (g j).val.length = N.val := fun j ↦ (g j).property
  have hfl := flatten_length N.val (fun j ↦ (g j).val) hgl m.val
  obtain ⟨v1, hv1, hv1v⟩ : ∃ v1 : Slice T, alloc.vec.VecArray.into_flattened v = ok v1 ∧
      v1.val = ((List.range m.val).map fun j ↦ (g j).val).flatten := by
    have hmap : (v.val.map Array.val) = (List.range m.val).map fun j ↦ (g j).val := by
      rw [hvv, List.map_map]; rfl
    unfold alloc.vec.VecArray.into_flattened core.slice.SliceArray.as_flattened
    have hle : (v.val.map Array.val).flatten.length ≤ Usize.max := by rw [hmap, hfl]; omega
    refine ⟨Slice.from _ hle, dite_eq_left hle, ?_⟩
    rw [Keccak256Proofs.slice_from_val, hmap]
  obtain ⟨r, hr, hrv⟩ := VerifierProofs.Library.vec_truncate v1 len
  refine ⟨r, ?_, ?_, fun w hw ↦ ?_⟩
  · unfold collect_chunks
    rsteps [hm, hv, hv1]
    exact hr
  · rw [hrv, List.length_take, hv1v, hfl]; omega
  · rw [hrv, List.getElem?_take, ite_eq_left hw, hv1v]
    exact flatten_getElem? N.val (fun j ↦ (g j).val) hgl m.val w (by omega)

/-- **`written`** is the buffer whose item at each multiple `w` of `ITEM` is `fill(w)`. -/
theorem written_spec {T0 : Type}
    (inst : core.ops.function.Fn T0 Std.Usize (Array F64 4096#usize)) (len : Std.Usize)
    (fill : T0) (A : ℕ → Array F64 4096#usize) (hfit : len.val + 4096 ≤ Usize.max)
    (h : ∀ w : Std.Usize, w.val < len.val → inst.call fill w = ok (A w.val)) :
    ∃ v : alloc.vec.Vec F64, ntt.written inst len fill = ok v ∧ v.val.length = len.val ∧
      ∀ w, w < len.val → v.val[w]? = (A (w / 4096 * 4096)).val[w % 4096]? := by
  unfold ntt.written
  refine collect_chunks_spec _ len fill (fun j ↦ A (j * 4096)) (by decide) hfit fun i hi ↦ ?_
  have hi' : i.val * 4096 < len.val := hi
  obtain ⟨i1, hi1, hi1v⟩ := VerifierProofs.Field.usize_mul i 4096#usize (by
    show i.val * 4096 ≤ _; omega)
  have hi1v' : i1.val = i.val * 4096 := hi1v
  show ntt.written.closure.Insts.CoreOpsFunctionFnTupleUsizeArrayF644096.call inst fill i = _
  unfold ntt.written.closure.Insts.CoreOpsFunctionFnTupleUsizeArrayF644096.call
  rsteps [item_eq, hi1]
  rw [← hi1v']
  exact h i1 (by omega)

/-! ## Items -/

/-- The item whose word `k` is the word `j k` of `src`. -/
def itemOf (src : List F64) (j : ℕ → ℕ) : Array F64 4096#usize :=
  Array.from ((List.range (4096#usize : Std.Usize).val).map fun k ↦ src[j k]!)
    (by rw [List.length_map, List.length_range])

theorem itemOf_get (src : List F64) (j : ℕ → ℕ) (k : ℕ) (hk : k < 4096) (hj : j k < src.length) :
    (itemOf src j).val[k]? = src[j k]? := by
  rw [itemOf, Array.from_val, List.getElem?_map, List.getElem?_range (show k < (4096#usize : Std.Usize).val from hk),
    List.getElem?_eq_getElem hj]
  simp [hj]

/-- An item is `itemOf` of the words it holds. -/
theorem eq_itemOf (A : Array F64 4096#usize) (src : List F64) (j : ℕ → ℕ)
    (hj : ∀ k, k < 4096 → j k < src.length) (h : ∀ k, k < 4096 → A.val[k]? = src[j k]?) :
    A = itemOf src j := by
  have hl : A.val.length = (4096#usize : Std.Usize).val := A.property
  have hl' : (itemOf src j).val.length = (4096#usize : Std.Usize).val := (itemOf src j).property
  refine Aeneas.Std.Array.ext _ _ (List.ext_getElem? fun k ↦ ?_)
  by_cases hk : k < 4096
  · rw [h k hk, itemOf_get src j k hk (hj k hk)]
  · rw [List.getElem?_eq_none (by rw [hl]; exact Nat.le_of_not_lt hk),
      List.getElem?_eq_none (by rw [hl']; exact Nat.le_of_not_lt hk)]

theorem loop_cont {α β : Type} (body : α → RustM (ControlFlow α β)) (a a' : α)
    (h : body a = ok (.cont a')) : loop body a = loop body a' := by
  rw [loop.eq_def, h, Aeneas.Std.bind_ok]

theorem loop_done {α β : Type} (body : α → RustM (ControlFlow α β)) (a : α) (r : β)
    (h : body a = ok (.done r)) : loop body a = ok r := by
  rw [loop.eq_def, h, Aeneas.Std.bind_ok]

theorem slice_is_empty {T : Type} (s : Slice T) :
    core.slice.Slice.is_empty s = ok (decide (s.val = [])) := by
  unfold core.slice.Slice.is_empty
  refine (Keccak256Proofs.bind_of_eq (VerifierProofs.Library.slice_len s) _).trans ?_
  refine congrArg ok (decide_eq_decide.mpr ?_)
  rw [UScalar.eq_equiv]
  simp [List.length_eq_zero_iff]

/-! ## `cyclic_item` -/

/-- The loop of `copy_cyclic`: the message from `pos` on, around its end. -/
theorem copy_cyclic_loop_spec (msg : Slice F64) (hmsg : 0 < msg.val.length) :
    ∀ (m : ℕ) (out : Slice F64) (pos : Std.Usize) (bk : Slice F64 → Slice F64),
      out.val.length ≤ m → pos.val < msg.val.length →
      ∃ out' : Slice F64, ntt.copy_cyclic_loop bk msg out pos = ok (bk out') ∧
        out'.val.length = out.val.length ∧
        ∀ k, k < out.val.length → out'.val[k]? = msg.val[(pos.val + k) % msg.val.length]? := by
  have hml := msg.property
  have hempty : ∀ (out : Slice F64) (pos : Std.Usize) (bk : Slice F64 → Slice F64),
      out.val = [] → ∃ out' : Slice F64, ntt.copy_cyclic_loop bk msg out pos = ok (bk out') ∧
        out'.val.length = out.val.length ∧
        ∀ k, k < out.val.length → out'.val[k]? = msg.val[(pos.val + k) % msg.val.length]? := by
    intro out pos bk he
    refine ⟨out, ?_, rfl, fun k hk ↦ by rw [he] at hk; simp at hk⟩
    unfold ntt.copy_cyclic_loop
    refine loop_done _ _ _ ?_
    show ntt.copy_cyclic_loop.body msg bk out pos = _
    unfold ntt.copy_cyclic_loop.body
    rsteps [slice_is_empty out]
    rw [ite_eq_left (by simpa using he)]
  intro m
  induction m with
  | zero =>
    intro out pos bk hm _
    exact hempty out pos bk (List.length_eq_zero_iff.1 (by omega))
  | succ m ih =>
    intro out pos bk hm hpos
    by_cases he : out.val = []
    · exact hempty out pos bk he
    have hol : 0 < out.val.length := List.length_pos_iff.2 he
    obtain ⟨i2, hi2, hi2v⟩ := VerifierProofs.Field.usize_sub (Slice.len msg) pos (by
      show pos.val ≤ msg.val.length; omega)
    have hi2v' : i2.val = msg.val.length - pos.val := hi2v
    obtain ⟨n, hn, hnv⟩ := usize_min (Slice.len out) i2
    have hnv' : n.val = min out.val.length (msg.val.length - pos.val) := by rw [hnv, hi2v']; rfl
    obtain ⟨s, back1, hmut1, hsv, hback1⟩ := slice_range_to_mut out n (by
      show n.val ≤ out.val.length; omega)
    obtain ⟨i3, hi3, hi3v⟩ := VerifierProofs.Field.usize_add pos n (by omega)
    obtain ⟨s1, hs1, hs1v⟩ := slice_range msg pos i3 (by omega) (by
      show i3.val ≤ msg.val.length; omega)
    have hs1l : s1.val.length = n.val := by rw [hs1v]; simp; omega
    have hsl : s.val.length = n.val := by rw [hsv]; simp; omega
    have hcp := f64_copy s s1 (by show s.val.length = s1.val.length; omega)
    have hb1 := hback1 s1 hs1l
    have hb1l : (back1 s1).val.length = out.val.length := by rw [hb1]; simp; omega
    obtain ⟨out2, back2, hmut2, hout2, hback2⟩ := slice_range_from_mut (back1 s1) n (by
      show n.val ≤ (back1 s1).val.length; omega)
    have hout2l : out2.val.length = out.val.length - n.val := by rw [hout2]; simp; omega
    obtain ⟨o2, ho2, ho2l, ho2k⟩ := ih out2 0#usize (fun s3 ↦ bk (back2 s3)) (by omega) hmsg
    have hres := hback2 o2 (by show o2.val.length = (back1 s1).val.length - n.val; omega)
    rw [hb1, List.take_left' hs1l] at hres
    refine ⟨back2 o2, ?_, by rw [hres]; simp; omega, fun k hk ↦ ?_⟩
    · unfold ntt.copy_cyclic_loop
      refine (loop_cont _ _ (fun s3 ↦ bk (back2 s3), out2, 0#usize) ?_).trans ho2
      show ntt.copy_cyclic_loop.body msg bk out pos = _
      unfold ntt.copy_cyclic_loop.body
      rsteps [slice_is_empty out]
      rw [ite_eq_right (by simpa using he)]
      rsteps [VerifierProofs.Library.slice_len out, VerifierProofs.Library.slice_len msg, hi2, hn,
        hmut1, hi3, hs1, hcp, hmut2]
      rfl
    · rw [hres]
      by_cases hkn : k < n.val
      · rw [List.getElem?_append_left (by omega), hs1v, List.getElem?_take,
          ite_eq_left (show k < i3.val - pos.val by omega), List.getElem?_drop,
          Nat.mod_eq_of_lt (by omega)]
      · rw [List.getElem?_append_right (by omega), hs1l, ho2k _ (by omega)]
        have hn' : n.val = msg.val.length - pos.val := by omega
        rw [show pos.val + k = (0#usize : Std.Usize).val + (k - n.val) + msg.val.length by
          show _ = 0 + _ + _; omega, Nat.add_mod_right]

/-- **`copy_cyclic`** writes the message from `pos` on, around its end. -/
theorem copy_cyclic_spec (msg out : Slice F64) (pos : Std.Usize) (hmsg : 0 < msg.val.length) :
    ∃ out' : Slice F64, ntt.copy_cyclic msg pos out = ok out' ∧
      out'.val.length = out.val.length ∧
      ∀ k, k < out.val.length → out'.val[k]? = msg.val[(pos.val + k) % msg.val.length]? := by
  obtain ⟨p1, hp1, hp1v⟩ := VerifierProofs.KeccakGkr.usize_mod pos (Slice.len msg) hmsg
  have hp1v' : p1.val = pos.val % msg.val.length := hp1v
  obtain ⟨out', ho, hol, hok⟩ := copy_cyclic_loop_spec msg hmsg out.val.length out p1
    (fun s ↦ s) (Nat.le_refl _) (by rw [hp1v']; exact Nat.mod_lt _ hmsg)
  refine ⟨out', ?_, hol, fun k hk ↦ ?_⟩
  · unfold ntt.copy_cyclic
    rsteps [VerifierProofs.Library.slice_len msg, hp1]
    exact ho
  · rw [hok k hk, hp1v', Nat.mod_add_mod]

/-- **`cyclic_item`** is the item at `pos` of the message repeated. -/
theorem cyclic_item_spec (msg : Slice F64) (pos : Std.Usize) (hmsg : 0 < msg.val.length) :
    ntt.cyclic_item msg pos =
      ok (itemOf msg.val fun k ↦ (pos.val + k) % msg.val.length) := by
  obtain ⟨a, ha, -⟩ := Keccak256Proofs.array_repeat 4096#usize
    stable_primitives.field.gf2_64.F64.Insts.CoreCloneClone (fun _ ↦ rfl)
    stable_primitives.field.gf2_64.F64.ZERO
  have hal : a.to_slice.val.length = 4096 := by simp
  obtain ⟨s1, hs1, hs1l, hs1k⟩ := copy_cyclic_spec msg a.to_slice pos hmsg
  have hfs : (a.from_slice s1).val = s1.val := by
    simp [Array.from_slice, show s1.val.length = 4096 by omega]
  have hres : a.from_slice s1 = itemOf msg.val fun k ↦ (pos.val + k) % msg.val.length :=
    eq_itemOf _ _ _ (fun k _ ↦ Nat.mod_lt _ hmsg) fun k hk ↦ by
      rw [hfs]; exact hs1k k (by omega)
  rw [← hres]
  unfold ntt.cyclic_item
  refine (Keccak256Proofs.bind_of_eq (v := stable_primitives.field.gf2_64.F64.ZERO) rfl _).trans ?_
  rsteps [ha]
  refine (Keccak256Proofs.bind_of_eq (v := (a.to_slice, a.from_slice)) rfl _).trans ?_
  rsteps [hs1]
  rfl

/-- **The buffer of a row-major message**: the message repeated, for any closure that is
`cyclic_item` of the message. -/
theorem cyclic_fill (inst : core.ops.function.Fn (Slice F64) Std.Usize (Array F64 4096#usize))
    (hcall : ∀ (m : Slice F64) (w : Std.Usize), inst.call m w = ntt.cyclic_item m w)
    (msg : Slice F64) (len : Std.Usize) (hmsg : 0 < msg.val.length)
    (hfit : len.val + 4096 ≤ Usize.max) :
    ∃ v : alloc.vec.Vec F64, ntt.written inst len msg = ok v ∧ v.val.length = len.val ∧
      ∀ w, w < len.val → v.val[w]? = msg.val[w % msg.val.length]? := by
  obtain ⟨v, hv, hvl, hvk⟩ := written_spec inst len msg
    (fun w ↦ itemOf msg.val fun k ↦ (w + k) % msg.val.length) hfit
    fun w _ ↦ (hcall msg w).trans (cyclic_item_spec msg w hmsg)
  refine ⟨v, hv, hvl, fun w hw ↦ ?_⟩
  rw [hvk w hw, itemOf_get _ _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ hmsg),
    Nat.div_add_mod']

/-! ## `lane_major_item` -/

/-- The word of a lane-major message of `n` blocks of `R` words that the word `w + k` of the
buffer holds: of the block `n - 1 - t` for the lane `t`, at the row modulo `R`. -/
def laneIdx (n R w k : ℕ) : ℕ := (n - 1 - (w + k) % n) * R + (w + k) / n % R

/-- `a[i] = x` within the array. -/
theorem array_update {T : Type} {N : Std.Usize} (a : Array T N) (i : Std.Usize) (x : T)
    (h : i.val < N.val) :
    ∃ a' : Array T N, Array.update a i x = ok a' ∧ a'.val = a.val.set i.val x := by
  have hs : Array.update a i x ⦃ a' => a'.val = a.val.set i.val x ⦄ := by
    step*
  exact WP.spec_imp_exists hs

/-- The rows of one lane: the words of the item whose lane is `t`. -/
theorem lane_rows_spec (n_lanes msg_rows w t : Std.Usize) (block : Slice F64) (msg : List F64)
    (κ : ℕ) (out : Array F64 4096#usize) (r0 : Std.Usize) (hR : msg_rows.val = 2 ^ κ)
    (ht : t.val < n_lanes.val) (hfit : w.val + 4096 + n_lanes.val ≤ Usize.max)
    (hbl : block.val.length = msg_rows.val)
    (hblock : ∀ j, j < msg_rows.val →
      block.val[j]? = msg[(n_lanes.val - 1 - t.val) * msg_rows.val + j]?)
    (hr0 : r0.val = w.val / n_lanes.val)
    (hout : ∀ k, k < 4096 → (w.val + k) % n_lanes.val < t.val →
      out.val[k]? = msg[laneIdx n_lanes.val msg_rows.val w.val k]?) :
    ∃ out', ntt.lane_major_item_loop0_loop0 n_lanes msg_rows w out t block r0 = ok out' ∧
      ∀ k, k < 4096 → (w.val + k) % n_lanes.val < t.val + 1 →
        out'.val[k]? = msg[laneIdx n_lanes.val msg_rows.val w.val k]? := by
  have hn : 0 < n_lanes.val := by omega
  obtain ⟨i1, hi1, hi1v⟩ := VerifierProofs.Field.usize_add w 4096#usize (by
    show w.val + 4096 ≤ _; omega)
  have hi1v' : i1.val = w.val + 4096 := hi1v
  obtain ⟨i2, hi2, hi2a, hi2b⟩ := div_ceil_spec i1 n_lanes hn (by omega)
  have key : ∀ (r k : ℕ), (w.val + k) % n_lanes.val = t.val → (w.val + k) / n_lanes.val = r →
      w.val + k = r * n_lanes.val + t.val := fun r k h1 h2 ↦ by
    have := Nat.div_add_mod (w.val + k) n_lanes.val
    rw [h1, h2, Nat.mul_comm] at this
    exact this.symm
  unfold ntt.lane_major_item_loop0_loop0
  refine loop_measure _
    (fun (st : Array F64 4096#usize × Std.Usize) ↦ st.2.val ≤ i2.val ∧
      ∀ k, k < 4096 → ((w.val + k) % n_lanes.val < t.val ∨
          ((w.val + k) % n_lanes.val = t.val ∧ (w.val + k) / n_lanes.val < st.2.val)) →
        st.1.val[k]? = msg[laneIdx n_lanes.val msg_rows.val w.val k]?)
    _ (fun st ↦ i2.val - st.2.val) ?_ (out, r0) ⟨?_, fun k hk hq ↦ ?_⟩
  · rintro ⟨A, r⟩ ⟨hr, hinv⟩
    dsimp only at hr hinv
    by_cases hlt : r.val < i2.val
    · right
      have hlt' : r < i2 := by scalar_tac
      have hrn : r.val * n_lanes.val + n_lanes.val ≤ i2.val * n_lanes.val := by
        have := Nat.mul_le_mul_right n_lanes.val (show r.val + 1 ≤ i2.val from hlt)
        rwa [Nat.add_mul, Nat.one_mul] at this
      obtain ⟨i3, hi3, hi3v⟩ := VerifierProofs.Field.usize_mul r n_lanes (by omega)
      obtain ⟨i4, hi4, hi4v⟩ := VerifierProofs.Field.usize_add i3 t (by omega)
      have hi4v' : i4.val = r.val * n_lanes.val + t.val := by rw [hi4v, hi3v]
      obtain ⟨r1, hr1, hr1v⟩ := VerifierProofs.Field.usize_add r 1#usize (by scalar_tac)
      have hr1v' : r1.val = r.val + 1 := hr1v
      obtain ⟨out1, hout1, hout1k⟩ : ∃ out1 : Array F64 4096#usize,
          (if i4 >= w then do
            let i5 ← i4 - w
            if i5 < 4096#usize then do
              let i6 ← msg_rows - 1#usize
              let i7 ← lift (r &&& i6)
              let f ← Slice.index_usize block i7
              Array.update A i5 f
            else ok A
          else ok A) = ok out1 ∧
          ∀ k, k < 4096 → ((w.val + k) % n_lanes.val < t.val ∨
              ((w.val + k) % n_lanes.val = t.val ∧ (w.val + k) / n_lanes.val < r.val + 1)) →
            out1.val[k]? = msg[laneIdx n_lanes.val msg_rows.val w.val k]? := by
        by_cases hw : i4 >= w
        · have hw' : w.val ≤ i4.val := by scalar_tac
          obtain ⟨i5, hi5, hi5v⟩ := VerifierProofs.Field.usize_sub i4 w hw'
          by_cases h5 : i5 < 4096#usize
          · have h5' : i5.val < 4096 := by scalar_tac
            obtain ⟨i6, hi6, hi6v⟩ := VerifierProofs.Field.usize_sub msg_rows 1#usize (by
              show 1 ≤ msg_rows.val; rw [hR]; exact Nat.two_pow_pos κ)
            have hi7 : (r &&& i6).val = r.val % msg_rows.val := by
              have : (r &&& i6).val = r.val &&& i6.val := by simp
              rw [this, hi6v, hR]
              exact Nat.and_two_pow_sub_one_eq_mod _ _
            have hmod : r.val % msg_rows.val < msg_rows.val :=
              Nat.mod_lt _ (by rw [hR]; exact Nat.two_pow_pos κ)
            obtain ⟨f, hf, hfv⟩ := VerifierProofs.Library.slice_index block (r &&& i6) (by
              show (r &&& i6).val < block.val.length; rw [hi7, hbl]; exact hmod)
            obtain ⟨A', hA', hA'v⟩ := array_update A i5 f h5'
            refine ⟨A', ?_, fun k hk hq ↦ ?_⟩
            · rw [ite_eq_left hw]
              rsteps [hi5]
              rw [ite_eq_left h5]
              rsteps [hi6]
              refine (Keccak256Proofs.bind_of_eq (v := r &&& i6) rfl _).trans ?_
              rsteps [hf]
              exact hA'
            · have hAl : i5.val < A.val.length := by rw [A.property]; exact h5'
              rw [hA'v]
              by_cases hk5 : k = i5.val
              · have hwk : w.val + k = t.val + r.val * n_lanes.val := by omega
                rw [hk5, List.getElem?_set_self hAl, ← hfv, hi7, hblock _ hmod, ← hk5, laneIdx,
                  hwk, Nat.add_mul_mod_self_right, Nat.add_mul_div_right _ _ hn,
                  Nat.mod_eq_of_lt ht, Nat.div_eq_of_lt ht, Nat.zero_add]
              · rw [List.getElem?_set_ne (Ne.symm hk5)]
                refine hinv k hk ?_
                rcases hq with hq | ⟨hq1, hq2⟩
                · exact Or.inl hq
                · refine Or.inr ⟨hq1, ?_⟩
                  by_contra hc
                  have := key r.val k hq1 (by omega)
                  omega
          · have h5' : 4096 ≤ i5.val := by scalar_tac
            refine ⟨A, ?_, fun k hk hq ↦ hinv k hk ?_⟩
            · rw [ite_eq_left hw]
              rsteps [hi5]
              rw [ite_eq_right h5]
            · rcases hq with hq | ⟨hq1, hq2⟩
              · exact Or.inl hq
              · refine Or.inr ⟨hq1, ?_⟩
                by_contra hc
                have := key r.val k hq1 (by omega)
                omega
        · have hw' : i4.val < w.val := by scalar_tac
          refine ⟨A, by rw [ite_eq_right hw], fun k hk hq ↦ hinv k hk ?_⟩
          rcases hq with hq | ⟨hq1, hq2⟩
          · exact Or.inl hq
          · refine Or.inr ⟨hq1, ?_⟩
            by_contra hc
            have := key r.val k hq1 (by omega)
            omega
      refine ⟨(out1, r1), ?_, ⟨by show r1.val ≤ i2.val; omega, fun k hk hq ↦ ?_⟩,
        by show i2.val - r1.val < i2.val - r.val; omega⟩
      · show ntt.lane_major_item_loop0_loop0.body n_lanes msg_rows w t block A r = _
        unfold ntt.lane_major_item_loop0_loop0.body
        rsteps [item_eq, hi1, hi2]
        rw [ite_eq_left hlt']
        rsteps [hi3, hi4, hout1, hr1]
        rfl
      · refine hout1k k hk ?_
        rw [← hr1v']
        exact hq
    · left
      have hge : ¬ r < i2 := by scalar_tac
      refine ⟨A, ?_, fun k hk hq ↦ hinv k hk ?_⟩
      · show ntt.lane_major_item_loop0_loop0.body n_lanes msg_rows w t block A r = _
        unfold ntt.lane_major_item_loop0_loop0.body
        rsteps [item_eq, hi1, hi2]
        rw [ite_eq_right hge]
      · by_cases hq' : (w.val + k) % n_lanes.val < t.val
        · exact Or.inl hq'
        · refine Or.inr ⟨by omega, Nat.div_lt_of_lt_mul ?_⟩
          rw [Nat.mul_comm]
          have := Nat.mul_le_mul_right n_lanes.val (Nat.le_of_not_lt hlt)
          omega
  · show r0.val ≤ i2.val
    rw [hr0]
    refine Nat.le_of_mul_le_mul_right ?_ hn
    have := Nat.div_mul_le_self w.val n_lanes.val
    omega
  · rcases hq with hq | ⟨-, hq2⟩
    · exact hout k hk hq
    · have := Nat.div_le_div_right (c := n_lanes.val) (Nat.le_add_right w.val k)
      have hq2' : (w.val + k) / n_lanes.val < r0.val := hq2
      omega

theorem laneIdx_lt (n R w k : ℕ) (hn : 0 < n) (hR : 0 < R) : laneIdx n R w k < n * R := by
  have hm : (w + k) % n < n := Nat.mod_lt _ hn
  have hr : (w + k) / n % R < R := Nat.mod_lt _ hR
  have := Nat.mul_le_mul_right R (show n - 1 - (w + k) % n + 1 ≤ n by omega)
  rw [Nat.add_mul, Nat.one_mul] at this
  rw [laneIdx]
  omega

/-- **`lane_major_item`** is the item at `w` of the lane-major message repeated and
interleaved. -/
theorem lane_major_item_spec (msg : Slice F64) (n_lanes msg_rows w : Std.Usize) (κ : ℕ)
    (hR : msg_rows.val = 2 ^ κ) (hn : 0 < n_lanes.val)
    (hmsg : msg.val.length = n_lanes.val * msg_rows.val)
    (hfit : w.val + 4096 + n_lanes.val ≤ Usize.max) :
    ntt.lane_major_item msg n_lanes msg_rows w =
      ok (itemOf msg.val (laneIdx n_lanes.val msg_rows.val w.val)) := by
  have hml := msg.property
  have hRpos : 0 < msg_rows.val := by rw [hR]; exact Nat.two_pow_pos κ
  obtain ⟨a, ha, -⟩ := Keccak256Proofs.array_repeat 4096#usize
    stable_primitives.field.gf2_64.F64.Insts.CoreCloneClone (fun _ ↦ rfl)
    stable_primitives.field.gf2_64.F64.ZERO
  obtain ⟨A, hA, hAk⟩ : ∃ A, ntt.lane_major_item_loop0 msg n_lanes msg_rows w a 0#usize = ok A ∧
      ∀ k, k < 4096 → A.val[k]? = msg.val[laneIdx n_lanes.val msg_rows.val w.val k]? := by
    unfold ntt.lane_major_item_loop0
    refine loop_measure _
      (fun (st : Array F64 4096#usize × Std.Usize) ↦ st.2.val ≤ n_lanes.val ∧
        ∀ k, k < 4096 → (w.val + k) % n_lanes.val < st.2.val →
          st.1.val[k]? = msg.val[laneIdx n_lanes.val msg_rows.val w.val k]?)
      _ (fun st ↦ n_lanes.val - st.2.val) ?_ (a, 0#usize)
      ⟨Nat.zero_le _, fun k _ hq ↦ absurd hq (Nat.not_lt_zero _)⟩
    rintro ⟨A, t⟩ ⟨ht, hinv⟩
    dsimp only at ht hinv
    by_cases hlt : t.val < n_lanes.val
    · right
      have hlt' : t < n_lanes := by scalar_tac
      obtain ⟨i, hi, hiv⟩ := VerifierProofs.Field.usize_sub n_lanes 1#usize (by scalar_tac)
      have hiv' : i.val = n_lanes.val - 1 := hiv
      obtain ⟨i1, hi1, hi1v⟩ := VerifierProofs.Field.usize_sub i t (by omega)
      obtain ⟨i3, hi3, hi3v⟩ := VerifierProofs.Field.usize_sub n_lanes t (by omega)
      have h3 : i3.val * msg_rows.val ≤ n_lanes.val * msg_rows.val :=
        Nat.mul_le_mul_right _ (by omega)
      have h13 : i3.val * msg_rows.val = i1.val * msg_rows.val + msg_rows.val := by
        rw [show i3.val = i1.val + 1 by omega, Nat.add_mul, Nat.one_mul]
      obtain ⟨i2, hi2, hi2v⟩ := VerifierProofs.Field.usize_mul i1 msg_rows (by omega)
      obtain ⟨i4, hi4, hi4v⟩ := VerifierProofs.Field.usize_mul i3 msg_rows (by omega)
      obtain ⟨block, hblock, hblockv⟩ := slice_range msg i2 i4 (by omega) (by
        show i4.val ≤ msg.val.length; omega)
      obtain ⟨r, hr, hrv⟩ := VerifierProofs.KeccakGkr.usize_div w n_lanes hn
      obtain ⟨out1, hout1, hout1k⟩ := lane_rows_spec n_lanes msg_rows w t block msg.val κ A r hR
        hlt hfit (by rw [hblockv]; simp; omega) (fun j hj ↦ by
          rw [hblockv, List.getElem?_take, ite_eq_left (show j < i4.val - i2.val by omega),
            List.getElem?_drop, hi2v, hi1v, hiv']) hrv hinv
      obtain ⟨t1, ht1, ht1v⟩ := VerifierProofs.Field.usize_add t 1#usize (by scalar_tac)
      have ht1v' : t1.val = t.val + 1 := ht1v
      refine ⟨(out1, t1), ?_, ⟨by show t1.val ≤ n_lanes.val; omega, fun k hk hq ↦
        hout1k k hk (by rw [← ht1v']; exact hq)⟩,
        by show n_lanes.val - t1.val < n_lanes.val - t.val; omega⟩
      show ntt.lane_major_item_loop0.body msg n_lanes msg_rows w A t = _
      unfold ntt.lane_major_item_loop0.body
      rw [ite_eq_left hlt']
      rsteps [hi, hi1, hi2, hi3, hi4, hblock, hr, hout1, ht1]
      rfl
    · left
      have hge : ¬ t < n_lanes := by scalar_tac
      refine ⟨A, ?_, fun k hk ↦ hinv k hk (by
        have := Nat.mod_lt (w.val + k) hn
        omega)⟩
      show ntt.lane_major_item_loop0.body msg n_lanes msg_rows w A t = _
      unfold ntt.lane_major_item_loop0.body
      rw [ite_eq_right hge]
  have hres : A = itemOf msg.val (laneIdx n_lanes.val msg_rows.val w.val) :=
    eq_itemOf _ _ _ (fun k _ ↦ by rw [hmsg]; exact laneIdx_lt _ _ _ _ hn hRpos) hAk
  rw [← hres]
  unfold ntt.lane_major_item
  refine (Keccak256Proofs.bind_of_eq (v := stable_primitives.field.gf2_64.F64.ZERO) rfl _).trans ?_
  rsteps [ha]
  exact hA

/-- **The buffer of a lane-major message**: the message's blocks repeated and interleaved, the
lane `t` from the block `n_lanes - 1 - t`, for any closure that is `lane_major_item` of the
message. -/
theorem lane_fill
    (inst : core.ops.function.Fn (Slice F64 × Std.Usize × Std.Usize) Std.Usize
      (Array F64 4096#usize))
    (hcall : ∀ (m : Slice F64) (a b w : Std.Usize),
      inst.call (m, a, b) w = ntt.lane_major_item m a b w)
    (msg : Slice F64) (n_lanes msg_rows len : Std.Usize) (κ : ℕ) (hR : msg_rows.val = 2 ^ κ)
    (hn : 0 < n_lanes.val) (hmsg : msg.val.length = n_lanes.val * msg_rows.val)
    (hfit : len.val + 4096 + n_lanes.val ≤ Usize.max) :
    ∃ v : alloc.vec.Vec F64, ntt.written inst len (msg, n_lanes, msg_rows) = ok v ∧
      v.val.length = len.val ∧
      ∀ w, w < len.val → v.val[w]? = msg.val[laneIdx n_lanes.val msg_rows.val 0 w]? := by
  have hRpos : 0 < msg_rows.val := by rw [hR]; exact Nat.two_pow_pos κ
  obtain ⟨v, hv, hvl, hvk⟩ := written_spec inst len (msg, n_lanes, msg_rows)
    (fun w ↦ itemOf msg.val (laneIdx n_lanes.val msg_rows.val w)) (by omega)
    fun w hw ↦ (hcall msg n_lanes msg_rows w).trans
      (lane_major_item_spec msg n_lanes msg_rows w κ hR hn hmsg (by omega))
  refine ⟨v, hv, hvl, fun w hw ↦ ?_⟩
  rw [hvk w hw, itemOf_get _ _ _ (Nat.mod_lt _ (by decide))
    (by rw [hmsg]; exact laneIdx_lt _ _ _ _ hn hRpos), laneIdx, laneIdx, Nat.div_add_mod',
    Nat.zero_add]

end PcsProofs.Ntt
