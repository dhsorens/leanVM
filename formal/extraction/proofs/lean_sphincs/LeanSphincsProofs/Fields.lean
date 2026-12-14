import LeanSphincsProofs.Verify

/-!
# The statement cuts the Rust fields out of the bytes

A Rust key or signature stands for its bytes (`toPublicKey`, `toSignature`, `Defs.lean`), and the
statement's verification cuts the key's and the signature's fields out of those
(`Sphincs.verifyBytes`). What it cuts is what the Rust fields lay out: the seed and the root, the
randomizer, the FORS openings, and each layer at the offset the layers below it leave
(`verifyBytes_eq_verdict`).
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM Std.Do
open HashSig Sphincs
open LeanVM.Semantics (KeccakState)
open lean_sphincs
open Keccak256Proofs

namespace LeanSphincsProofs

variable {π : KeccakState → KeccakState}

/-- The statement's verification on fields laid end to end, each of its length. -/
theorem verifyBytes_run (P root M R F : HashInput) (L : ℕ → HashInput) (hP : P.length = 18)
    (hroot : root.length = 18) (hM : M.length = 36) (hR : R.length = 18) (hF : F.length = 3168)
    (h0 : (L 0).length = 742) (h1 : (L 1).length = 742) (h2 : (L 2).length = 976) :
    Id.run (verifyBytes (inId π) (P ++ root) M (R ++ F ++ (L 0 ++ (L 1 ++ L 2)))) =
      verdict π P root M R F L := by
  have hlen : ¬((P ++ root).length ≠ 2 * valueBytes ∨ M.length ≠ 36 ∨
      (R ++ F ++ (L 0 ++ (L 1 ++ L 2))).length ≠ signatureByteCount) := by
    simp [hP, hroot, hM, hR, hF, h0, h1, h2, valueBytes, signatureByteCount_eq]
  have c1 : (P ++ root).take valueBytes = P := by
    rw [show valueBytes = P.length from hP.symm, List.take_left]
  have c2 : (P ++ root).drop valueBytes = root := by
    rw [show valueBytes = P.length from hP.symm, List.drop_left]
  have c3 : (R ++ F ++ (L 0 ++ (L 1 ++ L 2))).take valueBytes = R := by
    rw [List.append_assoc, show valueBytes = R.length from hR.symm, List.take_left]
  have c4 : ((R ++ F ++ (L 0 ++ (L 1 ++ L 2))).drop valueBytes).take
      (forsTreeCount * (forsTreeHeight + 1) * valueBytes) = F := by
    rw [List.append_assoc, show valueBytes = R.length from hR.symm, List.drop_left,
      show forsTreeCount * (forsTreeHeight + 1) * R.length = F.length by rw [hR, hF]; rfl,
      List.take_left]
  have c5 : (R ++ F ++ (L 0 ++ (L 1 ++ L 2))).drop
      (valueBytes + forsTreeCount * (forsTreeHeight + 1) * valueBytes) = L 0 ++ (L 1 ++ L 2) := by
    rw [show valueBytes + forsTreeCount * (forsTreeHeight + 1) * valueBytes = (R ++ F).length by
      rw [List.length_append, hR, hF]; rfl, List.drop_left]
  have hlow : 4 + chainCount * valueBytes + 5 * valueBytes = 742 := rfl
  have c6 : (L 0 ++ (L 1 ++ L 2)).take 742 = L 0 := by rw [← h0, List.take_left]
  have c7 : (L 0 ++ (L 1 ++ L 2)).drop 742 = L 1 ++ L 2 := by rw [← h0, List.drop_left]
  have c8 : (L 1 ++ L 2).take 742 = L 1 := by rw [← h1, List.take_left]
  have c9 : (L 1 ++ L 2).drop 742 = L 2 := by rw [← h1, List.drop_left]
  unfold verifyBytes
  rw [ite_eq_right hlen]
  simp only [c1, c2, c3, c4, c5, hlow, c6, c7, c8, c9, verdict, layersFrom, Id.run_bind]
  generalize Id.run (messageDigest (inId π) R P root M) = d
  obtain ⟨index, indices⟩ := d
  generalize hp : position index 0 = p
  obtain ⟨t, lf⟩ := p
  simp only
  generalize Id.run (forsPublicKeyFromSignature (inId π) P t lf indices F) = M0
  generalize Id.run (verifyLayer (inId π) P index 0 M0 (L 0)) = o0
  rcases o0 with _ | M1
  · rfl
  simp only [Id.run_bind]
  generalize Id.run (verifyLayer (inId π) P index 1 M1 (L 1)) = o1
  rcases o1 with _ | M2
  · rfl
  simp only [Id.run_bind]
  generalize Id.run (verifyLayer (inId π) P index 2 M2 (L 2)) = o2
  rcases o2 with _ | M3 <;> rfl

/-- **The statement's verification, on the bytes a Rust key and signature stand for, is its
verdict on their fields.** -/
theorem verifyBytes_eq_verdict (pk : scheme.LeanSphincsPublicKey) (m : Array Std.U8 36#usize)
    (sig : scheme.LeanSphincsSignature) :
    Id.run (verifyBytes (inId π) (publicKeyBytes pk) (bytes m.val) (signatureBytes sig)) =
      verdict π (bytes pk.pk_seed.val) (bytes pk.root.val) (bytes m.val)
        (bytes sig.randomizer.val) ((sig.fors.val.map forsOpeningBytes).flatten)
        (layerBytes sig) :=
  verifyBytes_run _ _ _ _ _ _ (by simp) (by simp) (by simp) (by simp)
    (by rw [flatten_length_const forsOpeningBytes 198 sig.fors.val
      (fun o _ => forsOpeningBytes_length o)]; simp)
    (layerBytes_length sig 0 (by decide)) (layerBytes_length sig 1 (by decide))
    (layerBytes_length sig 2 (by decide))

end LeanSphincsProofs
