import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

noncomputable section
namespace CEPPT
open Matrix
open scoped Matrix ComplexConjugate
abbrev Vec3 := EuclideanSpace ℂ (Fin 3)
abbrev Mat3 := Matrix (Fin 3) (Fin 3) ℂ
def col (x : Vec3) : Matrix (Fin 3) Unit ℂ := fun i _ => x i
def outer (x : Vec3) := col x * (col x)ᴴ
def act (B : Mat3) (x : Vec3) : Vec3 := B.toEuclideanLin x
local notation "⟪" x ", " y "⟫" => inner ℂ x y

theorem inner_trace (x y : Vec3) : ⟪x,y⟫ = ((col x)ᴴ * col y).trace := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, Matrix.trace, Matrix.diag,
    Matrix.mul_apply, Matrix.conjTranspose_apply, col, dotProduct, mul_comm]

theorem col_act (B : Mat3) (x : Vec3) : col (act B x) = B * col x := by
  ext i j
  rfl

theorem act_mul (A B : Mat3) (x : Vec3) : act (A*B) x = act A (act B x) := by
  apply WithLp.ofLp_injective 2
  change (A*B) *ᵥ WithLp.ofLp x = A *ᵥ (B *ᵥ WithLp.ofLp x)
  exact (Matrix.mulVec_mulVec _ _ _).symm

theorem adj_move (B : Mat3) (x y : Vec3) : ⟪act Bᴴ x,y⟫ = ⟪x,act B y⟫ := by
  simp only [inner_trace, col_act, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]

theorem trace_outer (x : Vec3) : (outer x).trace = ⟪x,x⟫ := by
  rw [outer, trace_mul_comm, ← inner_trace]

theorem trace_mul_outer (B : Mat3) (x : Vec3) :
    (B * outer x).trace = ⟪x,act B x⟫ := by
  rw [outer, ← Matrix.mul_assoc, trace_mul_comm, inner_trace, col_act]

theorem trace_outer_sq (x : Vec3) : (outer x * outer x).trace = ⟪x,x⟫ ^ 2 := by
  let T := (col x)ᴴ * col x
  have h : (outer x * outer x).trace = (T*T).trace := by
    unfold outer T
    rw [Matrix.mul_assoc, trace_mul_comm (col x)]
    simp only [Matrix.mul_assoc]
  rw [h, inner_trace]
  change (T*T).trace = T.trace ^ 2
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, pow_two]

/-- For top-right Bᴴ and bottom-left B, x is the original Schur defect and y is the transposed one. -/
theorem defect_grams (B C : Mat3) (x y : Vec3)
    (h₁ : C - B * Bᴴ = outer x) (h₂ : C - Bᴴ * B = outer y) :
    ⟪x,x⟫ = ⟪y,y⟫ ∧
    ⟪x,act B y⟫ = ⟪act Bᴴ x,y⟫ ∧
    ⟪y,act B y⟫ = ⟪act Bᴴ x,x⟫ ∧
    ⟪act Bᴴ x,act Bᴴ x⟫ = ⟪act B y,act B y⟫ := by
  let F := B * Bᴴ
  let G := Bᴴ * B
  have he : F + outer x = G + outer y := by
    change B*Bᴴ + outer x = Bᴴ*B + outer y
    rw [← h₁, ← h₂]
    abel
  have ht : F.trace = G.trace := trace_mul_comm _ _
  have htB : (B*F).trace = (B*G).trace := by
    unfold F G
    rw [trace_mul_cycle' B B Bᴴ]
    simp only [← Matrix.mul_assoc, trace_mul_cycle Bᴴ B B]
  have ht₂ : (F*F).trace = (G*G).trace := by
    unfold F G
    rw [Matrix.mul_assoc B Bᴴ, trace_mul_comm B]
    simp only [Matrix.mul_assoc]
  have h0 := congrArg Matrix.trace he
  simp only [trace_add, trace_outer, ht, add_right_inj] at h0
  have h1 := congrArg (fun M => (B*M).trace) he
  simp only [Matrix.mul_add, trace_add, trace_mul_outer, htB, add_right_inj] at h1
  have h2 := congrArg (fun M => (M*M).trace) he
  simp only [Matrix.add_mul, Matrix.mul_add, trace_add, trace_outer_sq, h0, ht₂,
    trace_mul_comm (outer x) F, trace_mul_comm (outer y) G, trace_mul_outer F x, trace_mul_outer G y] at h2
  refine ⟨h0,(adj_move B x y).symm,?_,?_⟩
  · rw [adj_move, h1]
  · have e : ⟪x,act F x⟫ = ⟪y,act G y⟫ := by linear_combination h2 / 2
    rw [adj_move]
    conv => rhs; rw [← conjTranspose_conjTranspose B, adj_move, conjTranspose_conjTranspose]
    simpa only [F,G,act_mul] using e
end CEPPT