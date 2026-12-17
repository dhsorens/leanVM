import PcsProofs.Run

/-!
# The two languages' sequencing

The verifier's programs and the prover's scripts are trees of moves, sequenced by `bind`
(`formal/Statement/Verifier/Transcript.lean`, `formal/Statement/Prover/Script.lean`). A theorem
about a Rust function takes the program and the script as a fragment followed by a continuation
(`At`, `Run.lean`), and a caller brings its own program to that shape with the laws here.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover
open Keccak256Proofs (bytes)
open VerifierProofs (perm)

namespace PcsProofs

variable {α β γ : Type}

/-- A program's `bind` is associative. -/
theorem program_bind_assoc (P : VerifierProgram α) (f : α → VerifierProgram β)
    (g : β → VerifierProgram γ) : (P.bind f).bind g = P.bind fun a ↦ (f a).bind g := by
  induction P with
  | ret a => rfl
  | fail => rfl
  | read k ih => simp only [VerifierProgram.bind, ih]
  | sample k ih => simp only [VerifierProgram.bind, ih]
  | grind bits k ih => simp only [VerifierProgram.bind, ih]
  | commit height width row k ih => simp only [VerifierProgram.bind, ih]
  | query i positions k ih => simp only [VerifierProgram.bind, ih]

/-- A script's `bind` is associative. -/
theorem script_bind_assoc (S : Script α) (f : α → Script β) (g : β → Script γ) :
    (S.bind f).bind g = S.bind fun a ↦ (f a).bind g := by
  induction S with
  | ret a => rfl
  | send x k ih => simp only [Script.bind, ih]
  | sample k ih => simp only [Script.bind, ih]
  | grind k ih => simp only [Script.bind, ih]
  | commit word k ih => simp only [Script.bind, ih]
  | query k ih => simp only [Script.bind, ih]

/-- A program's `do` is its `bind`. -/
theorem program_bind_eq (P : VerifierProgram α) (f : α → VerifierProgram β) :
    P >>= f = P.bind f := rfl

/-- A script's `do` is its `bind`. -/
theorem script_bind_eq (S : Script α) (f : α → Script β) : S >>= f = S.bind f := rfl

end PcsProofs
