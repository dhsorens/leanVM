import VerifierProofs.Bytecode.Defs
import VerifierProofs.FieldExtra

/-!
# `is_valid_encoding_of_a_leanisa_program` returns

`Bytecode::new` (`crates/verifier/src/bytecode.rs`) first checks that the words encode a program.
What the check decides is not used here: only that it returns, on every slice of words, reading
each word within the slice (`is_valid_encoding_spec`).
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM Std.Do
open Keccak256Proofs (bind_of_eq)
open verifier

namespace VerifierProofs.Bytecode

/-! ## `u64::count_ones` -/

/-- `next` on a range of `u32`: its start and the range after it, or nothing at the end. -/
theorem range_next_spec_u32 (i e : Std.U32) {Q}
    (h_lt : (h : i.val < e.val) → ∀ (s : Std.U32), s.val = i.val + 1 →
      (Q.1 (some i, { start := s, «end» := e })).down)
    (h_ge : i.val ≥ e.val → (Q.1 (none, { start := i, «end» := e })).down) :
    ⦃ ⌜ True ⌝ ⦄
    core.IteratorRange.next core.U32.Insts.CoreIterRangeStep { start := i, «end» := e }
    ⦃ Q ⦄ := by
  unfold core.IteratorRange.next core.U32.Insts.CoreIterRangeStep
  by_cases h : i.val < e.val
  · simp_all [compare, compareOfLessAndEq,
      core.U32.Insts.CoreCmpPartialOrdU32, core.mkUPartialOrd,
      core.U32.Insts.CoreCloneClone.clone,
      core.U32.Insts.CoreIterRangeStep.forward_checked,
      core.U32.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from,
      core.num.U32.MAX, core.num.U32.MIN,
      core.num.U32.checked_add, core.num.U32.overflowing_add,
      rust_primitives.arithmetic.overflowing_add_u32]
    have h1 : (UScalar.cast UScalarTy.U32 (1#usize)).val = 1 := by
      rw [UScalar.cast_val_eq]; rfl
    have hov := UScalar.overflowing_add_eq i (UScalar.cast UScalarTy.U32 1#usize)
    have hib := i.hBounds
    have heb := e.hBounds
    have hmax : UScalar.max UScalarTy.U32 = 4294967295 := by scalar_tac
    have hnb : UScalarTy.U32.numBits = 32 := rfl
    rw [hnb] at hib heb
    replace hov : (UScalar.overflowing_add i (UScalar.cast UScalarTy.U32 1#usize)).1.val =
        i.val + 1 ∧ (UScalar.overflowing_add i (UScalar.cast UScalarTy.U32 1#usize)).2 = false := by
      simp only [h1, hmax] at hov
      split at hov
      · omega
      · exact hov
    hax_mvcgen [uncurry]
    case vc1.hQ =>
      rename_i h0
      exfalso
      rw [UScalar.cast_val_eq] at h0
      revert h0
      rcases System.Platform.numBits_eq with hb | hb <;> simp [UScalarTy.numBits, hb, U32.rMax]
    case vc2.hQ =>
      rename_i h0 h2
      exfalso
      rw [UScalar.cast_val_eq] at h2
      simp at h2
    case vc3.hQ =>
      rename_i h0 h2 h3
      rw [hov.2] at h3
      cases h3
    case vc4.hQ =>
      rename_i h0 h2 h3
      exact h_lt _ hov.1
  · have h_ge' := h_ge (Nat.le_of_not_lt h)
    simp_all [core.U32.Insts.CoreCmpPartialOrdU32, core.mkUPartialOrd]
    hax_mvcgen
    grind

/-- `range_next_spec_u32`, as a specification `step` applies. -/
theorem range_next_u32 (i e : Std.U32) :
    core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.next
      core.U32.Insts.CoreIterRangeStep { start := i, «end» := e } ⦃ r =>
      (i.val < e.val ∧ ∃ s : Std.U32, s.val = i.val + 1 ∧ r = (some i, { start := s, «end» := e })) ∨
      (e.val ≤ i.val ∧ r = (none, { start := i, «end» := e })) ⦄ := by
  have t := range_next_spec_u32 i e
    (Q := PostCond.noThrow fun r => ⌜(i.val < e.val ∧ ∃ s : Std.U32, s.val = i.val + 1 ∧
      r = (some i, { start := s, «end» := e })) ∨ (e.val ≤ i.val ∧ r = (none, { start := i, «end» := e }))⌝)
    (fun h s hs => Or.inl ⟨h, s, hs, rfl⟩) (fun h => Or.inr ⟨h, rfl⟩)
  obtain ⟨v, hv⟩ := Hax.triple_noThrow_exists_ok t
  have hp := Hax.triple_noThrow_elim t hv
  exact Keccak256Proofs.spec_of_exists ⟨v, hv, hp⟩

/-- `u64::count_ones` returns. -/
theorem count_ones_total (x : Std.U64) : ∃ r, core.num.U64.count_ones x = ok r := by
  suffices h : ∃ r, core.num.U64.count_ones x = ok r ∧ True from
    let ⟨r, hr, _⟩ := h; ⟨r, hr⟩
  apply WP.spec_imp_exists
  unfold core.num.U64.count_ones core.num.U64.count_ones_loop
  apply loop.spec_decr_nat (fun p => p.1.«end».val - p.1.start.val)
    (fun p => p.1.«end» = 64#u32 ∧ p.1.start.val ≤ 64 ∧ p.2.val ≤ p.1.start.val)
  · rintro ⟨⟨i, en⟩, n⟩ ⟨hen, hi, hn⟩
    simp only at hen hi hn
    subst hen
    unfold core.num.U64.count_ones_loop.body
    step with range_next_u32 as ⟨r, it, hnext⟩
    rcases hnext with ⟨hlt, s, hs, rfl, rfl⟩ | ⟨hge, rfl, rfl⟩
    · simp only
      step as ⟨i1, hi1⟩
      simp only [lift, Aeneas.Std.bind_ok]
      have h64 : (64#u32 : Std.U32).val = 64 := rfl
      split
      · step as ⟨n1, hn1⟩
        exact ⟨by omega, by omega, by omega⟩
      · simp only [WP.spec_ok]
        exact ⟨trivial, by omega, by omega, by omega⟩
    · simp only [WP.spec_ok]
  · exact ⟨rfl, by simp, by simp⟩

/-! ## The check of an instruction -/

/-- A flag of a `KECCAK`'s flag word is read. -/
theorem flag_total (word : Std.U64) (k : Std.Usize) (hk : k.val < 64) :
    bytecode.keccak_flags_are_valid.closure.Insts.CoreOpsFunctionFnTupleUsizeBool.call word k
      ⦃ _ => True ⦄ := by
  unfold bytecode.keccak_flags_are_valid.closure.Insts.CoreOpsFunctionFnTupleUsizeBool.call
  step*

/-- `count_ones_total`, as a specification `step` applies. -/
theorem count_ones_spec (x : Std.U64) : core.num.U64.count_ones x ⦃ _ => True ⦄ :=
  Keccak256Proofs.spec_of_exists (let ⟨r, hr⟩ := count_ones_total x; ⟨r, hr, trivial⟩)

attribute [local step] count_ones_spec flag_total

/-- `keccak_flags_are_valid` returns. -/
theorem keccak_flags_total (word : Std.U64) :
    bytecode.keccak_flags_are_valid word ⦃ _ => True ⦄ := by
  unfold bytecode.keccak_flags_are_valid layout.KECCAK_FLAG_PLACE layout.KECCAK_FLAGS
    layout.KECCAK_FLAG_OUT_TWO layout.KECCAK_FLAG_OUT_ALL layout.KECCAK_FLAG_VAL
    layout.KECCAK_FLAG_IN_ODD layout.KECCAK_FLAG_OUT_ODD
  step*
  all_goals (split <;> step*)

/-- `next` on a range of `usize`, as a specification `step` applies. -/
theorem range_next_usize (i e : Std.Usize) :
    core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.next
      core.Usize.Insts.CoreIterRangeStep { start := i, «end» := e } ⦃ r =>
      (i.val < e.val ∧ ∃ s : Std.Usize, s.val = i.val + 1 ∧
        r = (some i, { start := s, «end» := e })) ∨
      (e.val ≤ i.val ∧ r = (none, { start := i, «end» := e })) ⦄ := by
  apply Keccak256Proofs.spec_of_exists
  by_cases h : i.val < e.val
  · obtain ⟨s, hs, hnext⟩ := Keccak256Proofs.range_next_lt i e h
    exact ⟨_, hnext, Or.inl ⟨h, s, hs, rfl⟩⟩
  · exact ⟨_, Keccak256Proofs.range_next_ge i e (by omega), Or.inr ⟨by omega, rfl⟩⟩

/-- `slots_are_zero` returns: each slot it reads, of the instruction `pc` of `n`, is within the
sixteen slots of the words. -/
theorem slots_are_zero_total (words : Slice Std.U64) (n pc first last : Std.Usize)
    (hlast : last.val ≤ 16) (hpc : pc.val < n.val) (hlen : words.length = 16 * n.val) :
    bytecode.slots_are_zero words n pc first last ⦃ _ => True ⦄ := by
  unfold bytecode.slots_are_zero bytecode.slots_are_zero_loop
  apply loop.spec_decr_nat (fun p => p.1.«end».val - p.1.start.val) (fun p => p.1.«end» = last)
  · rintro ⟨⟨i, en⟩, zero⟩ hen
    simp only at hen
    subst hen
    unfold bytecode.slots_are_zero_loop.body
    step with range_next_usize as ⟨r, it, hnext⟩
    rcases hnext with ⟨hlt, s, hs, rfl, rfl⟩ | ⟨hge, rfl, rfl⟩
    · simp only
      have hmul : i.val * n.val ≤ 15 * n.val := Nat.mul_le_mul_right _ (by omega)
      have hmax := words.property
      step*
    · simp only [WP.spec_ok]
  · rfl

/-- A step that returns, then a continuation meeting the specification on every result. -/
theorem spec_bind_of_exists {α β : Type} {x : RustM α} {f : α → RustM β} {P : β → Prop}
    (hx : ∃ a, x = ok a) (hf : ∀ a, f a ⦃ r => P r ⦄) : (x >>= f) ⦃ r => P r ⦄ := by
  obtain ⟨a, rfl⟩ := hx
  simpa using hf a

/-- `Option::is_none` returns. -/
theorem is_none_total {T : Type} (o : core.option.Option T) :
    core.option.Option.is_none o ⦃ _ => True ⦄ := by
  cases o <;> simp [core.option.Option.is_none, core.option.Option.is_some]

attribute [local step] is_none_total

/-- `opcode_of` returns. -/
theorem opcode_of_total (word : Std.U64) : bytecode.opcode_of word ⦃ _ => True ⦄ := by
  unfold bytecode.opcode_of bytecode.opcode_of_loop layout.N_TABLES
  apply loop.spec_decr_nat (fun p => p.1.«end».val - p.1.start.val)
    (fun p => p.1.«end» = 6#usize)
  · rintro ⟨⟨i, en⟩, opcode⟩ hen
    simp only at hen
    subst hen
    unfold bytecode.opcode_of_loop.body
    step with range_next_usize as ⟨r, it, hnext⟩
    rcases hnext with ⟨hlt, s, hs, rfl, rfl⟩ | ⟨hge, rfl, rfl⟩
    · simp only
      have h6 : (6#usize : Std.Usize).val = 6 := rfl
      step*
    · simp only [WP.spec_ok]
  · rfl

attribute [local step] slots_are_zero_total opcode_of_total keccak_flags_total

/-- `instruction_is_valid` returns, on an instruction `pc` of `n` whose sixteen slots are the
words. -/
theorem instruction_is_valid_total (words : Slice Std.U64) (n pc : Std.Usize)
    (hpc : pc.val < n.val) (hlen : words.length = 16 * n.val) :
    bytecode.instruction_is_valid words n pc ⦃ _ => True ⦄ := by
  unfold bytecode.instruction_is_valid layout.BUS_BITS bytecode.KECCAK_BYTECODE_FLAG_SLOT
  have hmax := words.property
  obtain ⟨slots, hslots, hslotsv⟩ := Library.usize_shl_one 4#usize (by scalar_tac)
  have hslots16 : slots.val ≤ 16 := by rw [hslotsv]; decide
  rw [hslots]
  simp only [Aeneas.Std.bind_ok]
  step
  split
  · step
    step
    step
    step
    split
    · step*
    · split
      · step
        step
        step as ⟨i6⟩
        step
        step
        step as ⟨i9⟩
        refine spec_bind_of_exists ?_ fun b1 ↦ ?_
        · split <;> (try split) <;> exact ⟨_, rfl⟩
        split <;> step*
      · step*
      · step*
      · step*
  · step*

/-- `usize::is_power_of_two` returns. -/
theorem is_power_of_two_total (x : Std.Usize) : ∃ b, core.num.Usize.is_power_of_two x = ok b := by
  unfold core.num.Usize.is_power_of_two
  split
  · rename_i h
    have hx : x.val ≠ 0 := by
      intro h0
      have : x = 0#usize := UScalar.eq_of_val_eq (by simpa using h0)
      simp [this] at h
    obtain ⟨i, hi, -⟩ : ∃ i : Std.Usize, x - 1#usize = ok i ∧ i.val = x.val - 1 := by
      have : x - 1#usize ⦃ i => i.val = x.val - 1 ⦄ := by step*
      exact WP.spec_imp_exists this
    exact ⟨_, (bind_of_eq hi _).trans ((bind_of_eq (v := x &&& i) rfl _).trans rfl)⟩
  · exact ⟨_, rfl⟩

attribute [local step] instruction_is_valid_total

/-- The loop of `is_valid_encoding_of_a_leanisa_program` over the `n` instructions returns. -/
theorem is_valid_encoding_loop_total (words : Slice Std.U64) (n : Std.Usize)
    (hlen : words.length = 16 * n.val) :
    bytecode.is_valid_encoding_of_a_leanisa_program_loop { start := 0#usize, «end» := n } words n
      true ⦃ _ => True ⦄ := by
  unfold bytecode.is_valid_encoding_of_a_leanisa_program_loop
  apply loop.spec_decr_nat (fun p => p.1.«end».val - p.1.start.val) (fun p => p.1.«end» = n)
  · rintro ⟨⟨i, en⟩, valid⟩ hen
    simp only at hen
    subst hen
    unfold bytecode.is_valid_encoding_of_a_leanisa_program_loop.body
    step with range_next_usize as ⟨r, it, hnext⟩
    rcases hnext with ⟨hlt, s, hs, rfl, rfl⟩ | ⟨hge, rfl, rfl⟩
    · simp only
      step*
    · simp only [WP.spec_ok]
  · rfl

/-- **`is_valid_encoding_of_a_leanisa_program` returns**, on every slice of words. -/
theorem is_valid_encoding_total (words : Slice Std.U64) :
    ∃ b, bytecode.is_valid_encoding_of_a_leanisa_program words = ok b := by
  suffices h : ∃ b, bytecode.is_valid_encoding_of_a_leanisa_program words = ok b ∧ True from
    let ⟨b, hb, _⟩ := h; ⟨b, hb⟩
  apply WP.spec_imp_exists
  unfold bytecode.is_valid_encoding_of_a_leanisa_program layout.BUS_BITS layout.MAX_LOG_BYTECODE
  rw [Library.slice_len words]
  simp only [Aeneas.Std.bind_ok]
  have hbits := Keccak256Proofs.numBits_ge
  have hl : words.len.val = words.val.length := by simp
  have hsize : words.val.length < Usize.size := by scalar_tac
  step as ⟨n, hn⟩
  refine spec_bind_of_exists (is_power_of_two_total n) fun b ↦ ?_
  split
  · step as ⟨i1, hi1⟩
    split
    · rename_i heq
      step as ⟨i2, hi2⟩
      split
      · refine is_valid_encoding_loop_total words n ?_
        have hlen : words.len.val = i1.val := by rw [heq]
        rw [hi1, hn, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, hl] at hlen
        have hle : words.val.length / 2 ^ 4 * 2 ^ 4 ≤ words.val.length := Nat.div_mul_le_self _ _
        rw [Nat.mod_eq_of_lt (by omega)] at hlen
        show words.val.length = _
        omega
      · step*
    · step*
  · step*

end VerifierProofs.Bytecode
