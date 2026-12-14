import VerifierProofs.Multilinear
import Statement.Verifier.RingSwitch

/-!
# Ring switching: `crates/verifier/src/ring_switch.rs`

One theorem per extracted function of `ring_switch.rs` against the statement's
(`formal/Statement/Verifier/RingSwitch.lean`), through the maps of
`VerifierProofs/Multilinear.lean`: a slice or vector of `E` stands for `s.val.map toE`.

`ring_switch` itself reads sixteen challenges from the transcript. `ring_switch_spec` takes what
`Transcript::samples` returned as a hypothesis, so it says nothing about the transcript: the
layer that owns the transcript's representation composes it with `Transcript::samples`' own
theorem to reach the statement's `ringSwitch`.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM LeanVM.Parameters LeanVM.Protocol.Verifier
open Keccak256Proofs (bind_of_eq)

namespace VerifierProofs.RingSwitch
open verifier
open VerifierProofs.Multilinear

theorem ring_map_width : ring_switch.RING_MAP_WIDTH = 8#usize := by
  simp [ring_switch.RING_MAP_WIDTH]

theorem frobenius8_def (v : E) (p : ℕ) : frobenius8 v p = E.pow v (2 ^ (8 * p)) := rfl

/-- `frobenius_8`: the statement's `frobenius8`. The Rust computes `8 * p` in a `usize`. -/
theorem frobenius_8_spec (value : field.E) (p : Std.Usize) (h : 8 * p.val ≤ Usize.max) :
    ∃ e, ring_switch.frobenius_8 value p = ok e ∧ toE e = frobenius8 (toE value) p.val := by
  unfold ring_switch.frobenius_8
  rw [ring_map_width]
  obtain ⟨i, hi, hiv⟩ := usize_mul 8#usize p (by simpa using h)
  have hiv' : i.val = 8 * p.val := by simpa using hiv
  obtain ⟨r, hr, -, hinv⟩ := Library.fold_list
    (core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator core.Usize.Insts.CoreIterRangeStep)
    ring_switch.frobenius_8.closure.Insts.CoreOpsFunctionFnMutPairEUsizeE ()
    Library.rangeRep (fun a x ↦ x.val = a)
    (fun it h ↦ ⟨it, Library.rangeRep_nil it h⟩) Library.rangeRep_cons
    (fun l (acc : field.E) ↦ l.length ≤ i.val ∧
      toE acc = E.pow (toE value) (2 ^ (i.val - l.length)))
    (fun a x rest acc _ hinv ↦ by
      obtain ⟨hl, hacc⟩ := hinv
      obtain ⟨e, he, hev⟩ := E.square_spec acc
      simp only [List.length_cons] at hl hacc
      refine ⟨e, (bind_of_eq he _).trans rfl, by omega, ?_⟩
      rw [hev, hacc, show i.val - rest.length = (i.val - (rest.length + 1)) + 1 by omega,
        E.pow_two_pow_succ])
    (List.range' 0 i.val) { start := 0#usize, «end» := i } value (by simp [Library.rangeRep])
    (by simp [E.pow_one])
  refine ⟨r, (bind_of_eq hi _).trans hr, ?_⟩
  rw [hinv, frobenius8_def, hiv']
  rfl

/-- `ring_psi`: the statement's `ringPsi`. -/
theorem ring_psi_spec (value : field.E) (g : Slice field.E) :
    ∃ e, ring_switch.ring_psi value g = ok e ∧
      toE e = ringPsi (toE value) (g.val.map toE) := by
  obtain ⟨zero, hzero, hzerov⟩ := E.ZERO_spec
  unfold ring_switch.ring_psi
  refine (Library.bind_exists hzero ?_)
  refine (Library.bind_exists (Library.slice_into_iter g) ?_)
  unfold ring_switch.ring_psi_loop
  refine Loops.list_loop (β := field.E × field.E) _ Library.sliceRep
    (fun l acc ↦ ((l.map toE).foldl (fun (acc : E × E) gB ↦ (acc.1 + gB * acc.2, acc.2 * acc.2))
      (toE acc.1, toE acc.2)).1 = ringPsi (toE value) (g.val.map toE)) _ ?_ ?_ g.val g
    (zero, value) rfl (by rw [hzerov]; rfl)
  · rintro it ⟨psi, power⟩ hrep hinv
    exact ⟨psi, (bind_of_eq (Library.sliceRep_nil it hrep) _).trans rfl, hinv⟩
  · rintro it x xs ⟨psi, power⟩ hrep hinv
    obtain ⟨it', hnext, hrep'⟩ := Library.sliceRep_cons it x xs hrep
    obtain ⟨e, he, hev⟩ := E.mul_spec x power
    obtain ⟨psi1, hpsi1, hpsi1v⟩ := E.add_assign_spec psi e
    obtain ⟨power1, hpower1, hpower1v⟩ := E.square_spec power
    refine ⟨it', (psi1, power1), ?_, hrep', ?_⟩
    · exact (bind_of_eq hnext _).trans ((bind_of_eq he _).trans ((bind_of_eq hpsi1 _).trans
        ((bind_of_eq hpower1 _).trans rfl)))
    · rw [← hinv, List.map_cons, List.foldl_cons, hpsi1v, hpower1v, hev]

/-- A range read from its end gives its last index. -/
theorem range_next_back_lt (s e : Std.Usize) (h : s.val < e.val) :
    ∃ e' : Std.Usize, e'.val = e.val - 1 ∧
      core.IteratorRange.next_back core.Usize.Insts.CoreIterRangeStep { start := s, «end» := e } =
        ok (some e', { start := s, «end» := e' }) := by
  have hsub := UScalar.overflowing_sub_eq e 1#usize
  have h1 : ¬ e.val < (1#usize).val := by simp; omega
  simp only [h1, ↓reduceIte] at hsub
  refine ⟨(UScalar.overflowing_sub e 1#usize).1, by simpa using hsub.1, ?_⟩
  have hov : ¬ e.val < 1 := by omega
  simp [core.IteratorRange.next_back, core.Usize.Insts.CoreCmpPartialOrdUsize, core.mkUPartialOrd,
    compare, compareOfLessAndEq, h, core.Usize.Insts.CoreIterRangeStep.backward_checked,
    core.convert.TryFromUTInfallible.Blanket.try_from, core.convert.From.Blanket.from,
    core.num.Usize.checked_sub, core.num.Usize.overflowing_sub,
    rust_primitives.arithmetic.overflowing_sub_usize, uoverflowing_sub, hov, UScalar.overflowing_sub]

/-- An empty range read from its end gives nothing. -/
theorem range_next_back_ge (s e : Std.Usize) (h : e.val ≤ s.val) :
    core.IteratorRange.next_back core.Usize.Insts.CoreIterRangeStep { start := s, «end» := e } =
      ok (none, { start := s, «end» := e }) := by
  have hlt : ¬ s.val < e.val := by omega
  by_cases heq : s.val = e.val <;>
    simp [core.IteratorRange.next_back, core.Usize.Insts.CoreCmpPartialOrdUsize,
      core.mkUPartialOrd, compare, compareOfLessAndEq, hlt, heq]

/-- A loop over `0..e` from its end: the body, with an index left, takes the last and keeps
`inv`, and with none left returns a result satisfying `post`. -/
theorem rev_range_loop {β γ : Type}
    (body : core.iter.adapters.rev.Rev (core.ops.range.Range Std.Usize) × β →
      RustM (ControlFlow (core.iter.adapters.rev.Rev (core.ops.range.Range Std.Usize) × β) γ))
    (inv : ℕ → β → Prop) (post : γ → Prop)
    (hdone : ∀ (e : Std.Usize) acc, e.val = 0 → inv 0 acc →
      ∃ r, body ({ iter := { start := 0#usize, «end» := e } }, acc) = ok (.done r) ∧ post r)
    (hstep : ∀ (e : Std.Usize) acc, 0 < e.val → inv e.val acc →
      ∃ (e' : Std.Usize) (acc' : β), e'.val = e.val - 1 ∧
        body ({ iter := { start := 0#usize, «end» := e } }, acc) =
          ok (.cont ({ iter := { start := 0#usize, «end» := e' } }, acc')) ∧
        inv e'.val acc') :
    ∀ (n : ℕ) (e : Std.Usize) (acc : β), e.val = n → inv e.val acc →
      ∃ r, loop body ({ iter := { start := 0#usize, «end» := e } }, acc) = ok r ∧ post r := by
  intro n
  induction n with
  | zero =>
    intro e acc he hinv
    obtain ⟨r, hbody, hr⟩ := hdone e acc he (he ▸ hinv)
    refine ⟨r, ?_, hr⟩
    rw [loop.eq_def, hbody, Aeneas.Std.bind_ok]
  | succ n ih =>
    intro e acc he hinv
    obtain ⟨e', acc', he', hbody, hinv'⟩ := hstep e acc (by omega) hinv
    rw [loop.eq_def, hbody, Aeneas.Std.bind_ok]
    exact ih e' acc' (by omega) hinv'

/-- `ring_target`: the statement's `ringTarget`. The Rust reads `f[p]` for every `p < 8`, where
the statement would read `0` past the end of `f`. -/
theorem ring_target_spec (s f g : Slice field.E) (hf : 8 ≤ f.length) :
    ∃ e, ring_switch.ring_target s f g = ok e ∧
      toE e = ringTarget (s.val.map toE) (f.val.map toE) (g.val.map toE) := by
  have hf' : 8 ≤ f.val.length := hf
  obtain ⟨images, himages, hall⟩ := Library.collect_map
    (core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT field.E)
    ring_switch.ring_target.closure.Insts.CoreOpsFunctionFnMutTupleShared1EE g
    Library.sliceRep Eq (fun it h ↦ ⟨it, Library.sliceRep_nil it h⟩)
    (fun it x xs h ↦ by
      obtain ⟨it', hnext, hrep'⟩ := Library.sliceRep_cons it x xs h
      exact ⟨x, it', hnext, rfl, hrep'⟩)
    (fun a y ↦ toE y = ringPsi (toE a) (g.val.map toE)) s.val s rfl
    (fun a _ x hx ↦ by
      subst hx
      obtain ⟨y, hy, hyv⟩ := ring_psi_spec a g
      exact ⟨y, (bind_of_eq hy _).trans rfl, hyv⟩)
    s.property
  have himg : images.val.map toE = (s.val.map toE).map (ringPsi · (g.val.map toE)) := by
    rw [Library.forall₂_map _ _ _ _ hall, List.map_map]
    rfl
  obtain ⟨zero, hzero, hzerov⟩ := E.ZERO_spec
  obtain ⟨gn, hgn, hgnv⟩ := E.GEN_spec
  unfold ring_switch.ring_target
  refine Library.bind_exists (Library.slice_iter s) ?_
  refine Library.bind_exists (v := ({ iter := s, f := g } : core.iter.adapters.map.Map
    (core.slice.iter.Iter field.E) ring_switch.ring_target.closure)) rfl ?_
  refine Library.bind_exists himages ?_
  refine Library.bind_exists hzero ?_
  refine Library.bind_exists hgn ?_
  refine Library.bind_exists (v := ({ iter := { start := 0#usize, «end» := 8#usize } } :
    core.iter.adapters.rev.Rev (core.ops.range.Range Std.Usize)))
    (by rw [ring_map_width]; rfl) ?_
  unfold ring_switch.ring_target_loop
  refine rev_range_loop (β := field.E × field.E) _
    (fun e acc ↦ e ≤ 8 ∧ ((List.range e).reverse.foldl (fun (acc : E × E) p ↦
        (acc.1 + (f.val.map toE).getD p 0 *
          frobenius8 (polyEval (images.val.map toE) (frobenius8 acc.2 1)) p, frobenius8 acc.2 1))
      (toE acc.1, toE acc.2)).1 =
        ringTarget (s.val.map toE) (f.val.map toE) (g.val.map toE)) _ ?_ ?_ 8 8#usize (zero, gn)
    rfl ⟨le_rfl, by rw [hzerov, hgnv, himg]; rfl⟩
  · rintro e ⟨target, z⟩ he ⟨-, hinv⟩
    exact ⟨target, (bind_of_eq (v := (none, ({ iter := { start := 0#usize, «end» := e } } :
      core.iter.adapters.rev.Rev (core.ops.range.Range Std.Usize))))
      ((bind_of_eq (range_next_back_ge 0#usize e (by omega)) _).trans rfl) _).trans rfl, hinv⟩
  · rintro e ⟨target, z⟩ he ⟨he8, hinv⟩
    obtain ⟨p, hp, hnext⟩ := range_next_back_lt 0#usize e he
    obtain ⟨z1, hz1, hz1v⟩ := frobenius_8_spec z 1#usize (by scalar_tac)
    obtain ⟨fp, hfp, hfpv⟩ := Library.slice_index f p (by show p.val < f.val.length; omega)
    obtain ⟨e1, he1, he1v⟩ := poly_eval_spec images z1
    obtain ⟨e2, he2, he2v⟩ := frobenius_8_spec e1 p (by scalar_tac)
    obtain ⟨e3, he3, he3v⟩ := E.mul_spec fp e2
    obtain ⟨target1, htarget1, htarget1v⟩ := E.add_assign_spec target e3
    refine ⟨p, (target1, z1), hp, ?_, by omega, ?_⟩
    · exact (bind_of_eq (v := (some p, ({ iter := { start := 0#usize, «end» := p } } :
        core.iter.adapters.rev.Rev (core.ops.range.Range Std.Usize))))
        ((bind_of_eq hnext _).trans rfl) _).trans ((bind_of_eq hz1 _).trans
        ((bind_of_eq hfp _).trans ((bind_of_eq (Library.vec_deref images) _).trans
        ((bind_of_eq he1 _).trans ((bind_of_eq he2 _).trans ((bind_of_eq he3 _).trans
        ((bind_of_eq htarget1 _).trans rfl)))))))
    · have hget : (f.val.map toE).getD p.val 0 = toE fp := by
        simp [List.getD, hfpv]
      rw [← hinv, show e.val = p.val + 1 by omega, List.range_succ, List.reverse_append,
        List.reverse_singleton, List.singleton_append, List.foldl_cons, htarget1v, he3v, he2v,
        he1v, hz1v, hget]
      rfl

/-- The inner loop of `ring_coefficients`: one coefficient `f_p · power` more for each power, and
each power raised by `frobenius8 · 1`. -/
theorem ring_coefficients_inner (f_p : field.E) (c pw : Slice field.E)
    (h : c.length + pw.length ≤ Usize.max) :
    ∃ c' pw' : Slice field.E,
      ring_switch.ring_coefficients_loop0_loop0 { start := 0#usize, «end» := Slice.len pw }
        (c : alloc.vec.Vec field.E) (pw : alloc.vec.Vec field.E) f_p =
          ok ((c' : alloc.vec.Vec field.E), (pw' : alloc.vec.Vec field.E)) ∧
      c'.val.map toE = c.val.map toE ++ (pw.val.map toE).map (toE f_p * ·) ∧
      pw'.val.map toE = (pw.val.map toE).map (frobenius8 · 1) := by
  have h' : c.val.length + pw.val.length ≤ Usize.max := h
  have hn : (Slice.len pw).val = pw.val.length := by simp
  unfold ring_switch.ring_coefficients_loop0_loop0
  refine Exists.elim (Loops.range_loop
    (β := alloc.vec.Vec field.E × alloc.vec.Vec field.E)
    (γ := alloc.vec.Vec field.E × alloc.vec.Vec field.E)
    (fun (iter1, coefficients1, powers1) ↦
      ring_switch.ring_coefficients_loop0_loop0.body f_p iter1 coefficients1 powers1)
    (Slice.len pw)
    (fun i acc ↦
      (acc.1 : Slice field.E).val.map toE =
        c.val.map toE ++ ((pw.val.map toE).take i).map (toE f_p * ·) ∧
      (acc.2 : Slice field.E).val.map toE =
        ((pw.val.map toE).map (frobenius8 · 1)).take i ++ (pw.val.map toE).drop i)
    (fun r ↦ (r.1 : Slice field.E).val.map toE =
        c.val.map toE ++ (pw.val.map toE).map (toE f_p * ·) ∧
      (r.2 : Slice field.E).val.map toE = (pw.val.map toE).map (frobenius8 · 1))
    ?_ ?_ 0#usize (c, pw) (by simp) (by simp)) ?_
  · rintro i ⟨(c1 : Slice field.E), (pw1 : Slice field.E)⟩ hi ⟨h1, h2⟩
    refine ⟨(c1, pw1), (bind_of_eq (Keccak256Proofs.range_next_ge i _ hi.ge) _).trans rfl, ?_, ?_⟩
    · rw [h1, hi, hn, List.take_of_length_le (by simp)]
    · rw [h2, hi, hn, List.take_of_length_le (by simp), List.drop_of_length_le (by simp)]
      simp
  · rintro i ⟨(c1 : Slice field.E), (pw1 : Slice field.E)⟩ hi ⟨h1, h2⟩
    have hi' : i.val < pw.val.length := by omega
    obtain ⟨i', hi'v, hnext⟩ := Keccak256Proofs.range_next_lt i _ hi
    have hl1 : c1.val.length = c.val.length + i.val := by
      have := congrArg List.length h1
      simpa [Nat.min_eq_left hi'.le] using this
    have hl2 : pw1.val.length = pw.val.length := by
      have := congrArg List.length h2
      simp only [List.length_map, List.length_append, List.length_take, List.length_drop] at this
      omega
    obtain ⟨e, he, hev⟩ := Library.vec_index pw1 i (by show i.val < pw1.val.length; omega)
    have hP : (pw.val.map toE)[i.val]? = some (toE e) := by
      have := congrArg (fun l ↦ l[i.val]?) h2
      simp only [List.getElem?_map, hev, Option.map_some] at this
      rw [this, Library.getElem?_take_drop _ _ _ _ (by simp; omega) le_rfl]
    obtain ⟨e1, he1, he1v⟩ := E.mul_spec f_p e
    obtain ⟨c2, hc2, hc2v⟩ := Loops.vec_push c1 e1 (by show c1.val.length < _; omega)
    obtain ⟨e2, he2, he2v⟩ := frobenius_8_spec e 1#usize (by scalar_tac)
    obtain ⟨old, back, hback, -, hbackv⟩ := Library.vec_index_mut pw1 i (by
      show i.val < pw1.val.length; omega)
    refine ⟨i', (c2, back e2), hi'v, ?_, ?_, ?_⟩
    · exact (bind_of_eq hnext _).trans ((bind_of_eq he _).trans ((bind_of_eq he1 _).trans
        ((bind_of_eq hc2 _).trans ((bind_of_eq he2 _).trans ((bind_of_eq hback _).trans rfl)))))
    · show (c2 : Slice field.E).val.map toE = _
      rw [hc2v, List.map_append, h1, hi'v, List.take_add_one, hP]
      simp [he1v]
    · show (back e2 : Slice field.E).val.map toE = _
      rw [hbackv, List.map_set, h2, hi'v]
      refine Library.set_take_drop _ _ _ _ ?_ (by simpa using hi')
      rw [List.getElem?_map, hP, he2v]
      rfl
  · rintro ⟨(c' : Slice field.E), (pw' : Slice field.E)⟩ ⟨hr, h1, h2⟩
    exact ⟨c', pw', hr, h1, h2⟩

/-- `ring_coefficients`: the statement's `ringCoefficients`. The Rust pushes `|f| · |g|`
coefficients on a vector, which must fit a `usize`. -/
theorem ring_coefficients_spec (f g : Slice field.E) (h : f.length * g.length ≤ Usize.max) :
    ∃ v, ring_switch.ring_coefficients f g = ok v ∧
      v.val.map toE = ringCoefficients (f.val.map toE) (g.val.map toE) := by
  have h' : f.val.length * g.val.length ≤ Usize.max := h
  obtain ⟨c0, hc0, hc0v⟩ := Loops.vec_new field.E
  obtain ⟨pw0, hpw0, hpw0v⟩ := Library.to_vec field.E.Insts.CoreCloneClone E.clone_eq g
  unfold ring_switch.ring_coefficients
  refine Library.bind_exists (v := c0) hc0 ?_
  refine Library.bind_exists hpw0 ?_
  refine Library.bind_exists (Library.slice_into_iter f) ?_
  unfold ring_switch.ring_coefficients_loop0
  refine Loops.list_loop (β := alloc.vec.Vec field.E × alloc.vec.Vec field.E) _ Library.sliceRep
    (fun l acc ↦ (acc.2 : Slice field.E).val.length = g.val.length ∧
      (acc.1 : Slice field.E).val.length + l.length * g.val.length ≤ Usize.max ∧
      ((l.map toE).foldl (fun (acc : List E × List E) fP ↦
          (acc.1 ++ acc.2.map (fP * ·), acc.2.map (frobenius8 · 1)))
        ((acc.1 : Slice field.E).val.map toE, (acc.2 : Slice field.E).val.map toE)).1 =
        ringCoefficients (f.val.map toE) (g.val.map toE)) _ ?_ ?_ f.val f (c0, pw0) rfl
    ⟨by rw [hpw0v], by rw [hc0v]; simpa using h', by rw [hc0v, hpw0v]; rfl⟩
  · rintro it ⟨(c : Slice field.E), (pw : Slice field.E)⟩ hrep ⟨-, -, hinv⟩
    exact ⟨c, (bind_of_eq (Library.sliceRep_nil it hrep) _).trans rfl, hinv⟩
  · rintro it x xs ⟨(c : Slice field.E), (pw : Slice field.E)⟩ hrep ⟨hpl, hcl, hinv⟩
    obtain ⟨it', hnext, hrep'⟩ := Library.sliceRep_cons it x xs hrep
    have hpl' : pw.val.length = g.val.length := hpl
    have hcl' : c.val.length + (xs.length * g.val.length + g.val.length) ≤ Usize.max := by
      simpa only [List.length_cons, Nat.add_mul, Nat.one_mul] using hcl
    obtain ⟨c', pw', hinner, hc', hpw'⟩ := ring_coefficients_inner x c pw (by
      show c.val.length + pw.val.length ≤ _; omega)
    refine ⟨it', (c', pw'), ?_, hrep', ?_, ?_, ?_⟩
    · exact (bind_of_eq hnext _).trans ((bind_of_eq (Library.vec_len pw) _).trans
        ((bind_of_eq hinner _).trans rfl))
    · have := congrArg List.length hpw'
      simpa [hpl'] using this
    · have := congrArg List.length hc'
      simp only [List.length_map, List.length_append] at this
      show c'.val.length + _ ≤ _
      omega
    · rw [← hinv, List.map_cons, List.foldl_cons, hc', hpw']

/-- The inner loop of `ring_weight`: the product of `1 + value + challenge` over the Frobenius
powers and the opening point, from `c`, and each power squared. -/
theorem ring_weight_inner (r_prime fr : Slice field.E) (c : field.E)
    (h : fr.length = r_prime.length) :
    ∃ (fr' : Slice field.E) (product : field.E),
      ring_switch.ring_weight_loop0_loop0 { start := 0#usize, «end» := Slice.len fr } r_prime
        (fr : alloc.vec.Vec field.E) c = ok ((fr' : alloc.vec.Vec field.E), product) ∧
      toE product = (List.zip (fr.val.map toE) (r_prime.val.map toE)).foldl
        (fun product (value, challenge) ↦ product * (1 + value + challenge)) (toE c) ∧
      fr'.val.map toE = (fr.val.map toE).map fun value ↦ value * value := by
  have h' : fr.val.length = r_prime.val.length := h
  have hn : (Slice.len fr).val = fr.val.length := by simp
  unfold ring_switch.ring_weight_loop0_loop0
  refine Exists.elim (Loops.range_loop
    (β := alloc.vec.Vec field.E × field.E) (γ := alloc.vec.Vec field.E × field.E)
    (fun (iter1, frobenius1, product1) ↦
      ring_switch.ring_weight_loop0_loop0.body r_prime iter1 frobenius1 product1)
    (Slice.len fr)
    (fun i acc ↦
      (acc.1 : Slice field.E).val.map toE =
        ((fr.val.map toE).map fun value ↦ value * value).take i ++ (fr.val.map toE).drop i ∧
      toE acc.2 = ((List.zip (fr.val.map toE) (r_prime.val.map toE)).take i).foldl
        (fun product (value, challenge) ↦ product * (1 + value + challenge)) (toE c))
    (fun r ↦ toE r.2 = (List.zip (fr.val.map toE) (r_prime.val.map toE)).foldl
        (fun product (value, challenge) ↦ product * (1 + value + challenge)) (toE c) ∧
      (r.1 : Slice field.E).val.map toE = (fr.val.map toE).map fun value ↦ value * value)
    ?_ ?_ 0#usize (fr, c) (by simp) (by simp)) ?_
  · rintro i ⟨(fr1 : Slice field.E), product⟩ hi ⟨h1, h2⟩
    refine ⟨(fr1, product), (bind_of_eq (Keccak256Proofs.range_next_ge i _ hi.ge) _).trans rfl,
      ?_, ?_⟩
    · show toE product = _
      rw [h2, hi, hn, List.take_of_length_le (by simp)]
    · rw [h1, hi, hn, List.take_of_length_le (by simp), List.drop_of_length_le (by simp)]
      simp
  · rintro i ⟨(fr1 : Slice field.E), product⟩ hi ⟨h1, h2⟩
    have hi' : i.val < fr.val.length := by omega
    obtain ⟨i', hi'v, hnext⟩ := Keccak256Proofs.range_next_lt i _ hi
    have hl : fr1.val.length = fr.val.length := by
      have := congrArg List.length h1
      simp only [List.length_map, List.length_append, List.length_take, List.length_drop] at this
      omega
    obtain ⟨e, he, hev⟩ := Library.vec_index fr1 i (by show i.val < fr1.val.length; omega)
    have hF : (fr.val.map toE)[i.val]? = some (toE e) := by
      have := congrArg (fun l ↦ l[i.val]?) h1
      simp only [List.getElem?_map, hev, Option.map_some] at this
      rw [this, Library.getElem?_take_drop _ _ _ _ (by simp; omega) le_rfl]
    obtain ⟨one, hone, honev⟩ := E.ONE_spec
    obtain ⟨e2, he2, he2v⟩ := E.add_spec one e
    obtain ⟨e3, he3, he3v⟩ := Library.slice_index r_prime i (by
      show i.val < r_prime.val.length; omega)
    obtain ⟨e4, he4, he4v⟩ := E.add_spec e2 e3
    obtain ⟨product1, hproduct1, hproduct1v⟩ := E.mul_assign_spec product e4
    obtain ⟨e5, he5, he5v⟩ := E.square_spec e
    obtain ⟨old, back, hback, -, hbackv⟩ := Library.vec_index_mut fr1 i (by
      show i.val < fr1.val.length; omega)
    refine ⟨i', (back e5, product1), hi'v, ?_, ?_, ?_⟩
    · exact (bind_of_eq hnext _).trans ((bind_of_eq he _).trans ((bind_of_eq hone _).trans
        ((bind_of_eq he2 _).trans ((bind_of_eq he3 _).trans ((bind_of_eq he4 _).trans
        ((bind_of_eq hproduct1 _).trans ((bind_of_eq he5 _).trans
        ((bind_of_eq hback _).trans rfl))))))))
    · show (back e5 : Slice field.E).val.map toE = _
      rw [hbackv, List.map_set, h1, hi'v]
      refine Library.set_take_drop _ _ _ _ ?_ (by simpa using hi')
      rw [List.getElem?_map, hF, he5v]
      rfl
    · show toE product1 = _
      have hz : (List.zip (fr.val.map toE) (r_prime.val.map toE))[i.val]? =
          some (toE e, toE e3) :=
        List.getElem?_zip_eq_some.mpr ⟨hF, by rw [List.getElem?_map, he3v]; rfl⟩
      rw [hi'v, List.take_add_one, hz, List.foldl_append, ← h2, hproduct1v, he4v, he2v, honev]
      rfl
  · rintro ⟨(fr' : Slice field.E), product⟩ ⟨hr, h1, h2⟩
    exact ⟨fr', product, hr, h1, h2⟩

/-- `ring_weight`: the statement's `ringWeight`. The Rust asserts `r` and `r_prime` as long as
each other. -/
theorem ring_weight_spec (r r_prime coefficients : Slice field.E)
    (h : r.length = r_prime.length) :
    ∃ e, ring_switch.ring_weight r r_prime coefficients = ok e ∧
      toE e = ringWeight (r.val.map toE) (r_prime.val.map toE) (coefficients.val.map toE) := by
  obtain ⟨zero, hzero, hzerov⟩ := E.ZERO_spec
  obtain ⟨fr0, hfr0, hfr0v⟩ := Library.to_vec field.E.Insts.CoreCloneClone E.clone_eq r
  unfold ring_switch.ring_weight
  rust_steps [Library.slice_len r, Library.slice_len r_prime, Library.massert_len r r_prime h,
    hzero, hfr0, Library.slice_into_iter coefficients]
  unfold ring_switch.ring_weight_loop0
  refine Loops.list_loop (β := field.E × alloc.vec.Vec field.E) _ Library.sliceRep
    (fun l acc ↦ (acc.2 : Slice field.E).val.length = r_prime.val.length ∧
      ((l.map toE).foldl (fun (acc : E × List E) c ↦
          (acc.1 + (List.zip acc.2 (r_prime.val.map toE)).foldl
            (fun product (value, challenge) ↦ product * (1 + value + challenge)) c,
            acc.2.map fun value ↦ value * value))
        (toE acc.1, (acc.2 : Slice field.E).val.map toE)).1 =
        ringWeight (r.val.map toE) (r_prime.val.map toE) (coefficients.val.map toE)) _ ?_ ?_
    coefficients.val coefficients (zero, fr0) rfl
    ⟨by rw [hfr0v]; exact h, by rw [hzerov, hfr0v]; rfl⟩
  · rintro it ⟨total, (fr : Slice field.E)⟩ hrep ⟨-, hinv⟩
    exact ⟨total, (bind_of_eq (Library.sliceRep_nil it hrep) _).trans rfl, hinv⟩
  · rintro it x xs ⟨total, (fr : Slice field.E)⟩ hrep ⟨hl, hinv⟩
    obtain ⟨it', hnext, hrep'⟩ := Library.sliceRep_cons it x xs hrep
    obtain ⟨fr', product, hinner, hproduct, hfr'⟩ := ring_weight_inner r_prime fr x hl
    obtain ⟨total1, htotal1, htotal1v⟩ := E.add_assign_spec total product
    refine ⟨it', (total1, fr'), ?_, hrep', ?_, ?_⟩
    · exact (bind_of_eq hnext _).trans ((bind_of_eq (Library.vec_len fr) _).trans
        ((bind_of_eq hinner _).trans ((bind_of_eq htotal1 _).trans rfl)))
    · have := congrArg List.length hfr'
      have hl' : fr.val.length = r_prime.val.length := hl
      simpa [hl'] using this
    · rw [← hinv, List.map_cons, List.foldl_cons, htotal1v, hproduct, hfr']

/-- The weight `ring_switch` returns, the point and the coefficients, taken at an opening point:
the statement's `ringWeight` there. The point it holds and the opening point are as long as each
other, as `ring_weight` asserts. -/
theorem weight_at_spec (w : ring_switch.RingWeight) (r_prime : Slice field.E)
    (h : w.point.length = r_prime.length) :
    ∃ e, ring_switch.RingWeight.at w r_prime = ok e ∧
      toE e = ringWeight (w.point.val.map toE) (r_prime.val.map toE)
        (w.coefficients.val.map toE) := by
  obtain ⟨(v : Slice field.E), (v1 : Slice field.E)⟩ := w
  obtain ⟨e, he, hev⟩ := ring_weight_spec v r_prime v1 h
  exact ⟨e, (bind_of_eq (Library.vec_deref v) _).trans
    ((bind_of_eq (Library.vec_deref v1) _).trans he), hev⟩

/-- `s.split_at(mid)` within the slice. -/
theorem split_at {T : Type} (s : Slice T) (mid : Std.Usize) (h : mid.val ≤ s.length) :
    ∃ a b : Slice T, core.slice.Slice.split_at s mid = ok (a, b) ∧ a.val = s.val.take mid.val ∧
      b.val = s.val.drop mid.val := by
  have hs : Std.core.slice.Slice.split_at s mid
      ⦃ r => r.1.val = s.val.take mid.val ∧ r.2.val = s.val.drop mid.val ⦄ := by
    step*
  obtain ⟨⟨a, b⟩, hr, ha, hb⟩ := WP.spec_imp_exists hs
  exact ⟨a, b, hr, ha, hb⟩

/-- `ring_switch`, given the sixteen challenges `Transcript::samples` returned: the statement's
`ringTarget` and `ringCoefficients` on their first and last eight, the weight holding the point
and the coefficients, and the transcript as `samples` left it. -/
theorem ring_switch_spec (point : alloc.vec.Vec field.E) (s : Slice field.E)
    (t t' : transcript.Transcript) (challenges : alloc.vec.Vec field.E)
    (hsamples : transcript.Transcript.samples t 16#usize = ok (challenges, t'))
    (hlen : challenges.length = 16) :
    ∃ target coefficients,
      ring_switch.ring_switch point s t = ok ((target, { point, coefficients }), t') ∧
      toE target = ringTarget (s.val.map toE) ((challenges.val.map toE).take ringMapWidth)
        ((challenges.val.map toE).drop ringMapWidth) ∧
      coefficients.val.map toE = ringCoefficients ((challenges.val.map toE).take ringMapWidth)
        ((challenges.val.map toE).drop ringMapWidth) := by
  have hlen' : challenges.val.length = 16 := hlen
  obtain ⟨i, hi, hiv⟩ := usize_mul 2#usize 8#usize (by scalar_tac)
  have hi16 : i = 16#usize := by
    rw [UScalar.eq_equiv, hiv]
    rfl
  subst hi16
  obtain ⟨f, g, hsplit, hf, hg⟩ := split_at (challenges : Slice field.E) 8#usize (by
    show 8 ≤ challenges.val.length; omega)
  obtain ⟨coefficients, hcoefficients, hcoefficientsv⟩ := ring_coefficients_spec f g (by
    show f.val.length * g.val.length ≤ _
    rw [hf, hg, List.length_take, List.length_drop, hlen']
    scalar_tac)
  obtain ⟨target, htarget, htargetv⟩ := ring_target_spec s f g (by
    show 8 ≤ f.val.length
    rw [hf, List.length_take, hlen']
    decide)
  refine ⟨target, coefficients, ?_, ?_, ?_⟩
  · unfold ring_switch.ring_switch
    rw [ring_map_width]
    exact (bind_of_eq hi _).trans ((bind_of_eq hsamples _).trans
      ((bind_of_eq (Library.vec_deref challenges) _).trans ((bind_of_eq hsplit _).trans
      ((bind_of_eq hcoefficients _).trans ((bind_of_eq htarget _).trans rfl)))))
  · rw [htargetv, hf, hg, List.map_take, List.map_drop]
    rfl
  · rw [hcoefficientsv, hf, hg, List.map_take, List.map_drop]
    rfl

end VerifierProofs.RingSwitch
