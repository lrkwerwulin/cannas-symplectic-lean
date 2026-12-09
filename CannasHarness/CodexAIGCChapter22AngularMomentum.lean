import CannasHarness.CodexAIGCChapter18HamiltonGradient

/-! Cannas da Silva §22.4 PDF 145:b009 and 146:b001–002:
the actual cross-product infinitesimal expression has the printed
Hamiltonian component on the native canonical R⁶. No global SO(3)
Lie-group action is asserted in this file. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold BigOperators

namespace CannasHarness.Smooth.Ch22AngularMomentum
open Ch18Gradient
local notation "V" => Coordinates 3
local notation "P" => Phase 3
local notation "I" => 𝓘(ℝ,P)

/-- The literal oriented cross product on the Euclidean model. -/
def cross (a b : V) : V := WithLp.toLp 2 ![
  a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

/-- The infinitesimal rotation expression of the book. -/
def infinitesimal (a : V) (p : P) : P := (cross a p.1, cross a p.2)

/-- The unscaled dual angular momentum of a point in phase space. -/
def angularMomentum (p : P) : V →L[ℝ] ℝ := innerSL ℝ (cross p.1 p.2)

theorem angularMomentum_component (p : P) (a : V) :
    angularMomentum p a = ∑ i : Fin 3, cross p.1 p.2 i * a i := by
  simp [angularMomentum, innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    mul_comm]

private def coord (i : Fin 3) (left : Bool) : P →L[ℝ] ℝ :=
  (EuclideanSpace.proj i).comp
    (if left then ContinuousLinearMap.fst ℝ V V else ContinuousLinearMap.snd ℝ V V)

private def bracket (i j : Fin 3) (p : P) : ℝ :=
  coord i true p * coord j false p - coord j true p * coord i false p

private def bracketD (i j : Fin 3) (p : P) : P →L[ℝ] ℝ :=
  coord i true p • coord j false + coord j false p • coord i true -
  (coord j true p • coord i false + coord i false p • coord j true)

set_option maxHeartbeats 800000 in
private theorem bracket_hasFDerivAt (i j : Fin 3) (p : P) :
    HasFDerivAt (bracket i j) (bracketD i j p) p := by
  unfold bracket bracketD
  exact (((coord i true).hasFDerivAt).mul ((coord j false).hasFDerivAt)).sub
    (((coord j true).hasFDerivAt).mul ((coord i false).hasFDerivAt))

private def componentD (a : V) (p : P) : P →L[ℝ] ℝ :=
  a 0 • bracketD 1 2 p + a 1 • bracketD 2 0 p + a 2 • bracketD 0 1 p

private theorem component_hasFDerivAt (a : V) (p : P) :
    HasFDerivAt (fun q : P ↦ angularMomentum q a) (componentD a p) p := by
  have he : (fun q : P ↦ angularMomentum q a) =
      fun q ↦ a 0 * bracket 1 2 q + a 1 * bracket 2 0 q + a 2 * bracket 0 1 q := by
    funext q
    rw [angularMomentum_component, Fin.sum_univ_three]
    dsimp [cross, bracket, coord]
    ring
  rw [he]
  exact (((bracket_hasFDerivAt 1 2 p).const_mul (a 0)).add
      ((bracket_hasFDerivAt 2 0 p).const_mul (a 1))).add
      ((bracket_hasFDerivAt 0 1 p).const_mul (a 2))

/-- The printed positive sign holds on the actual native canonical form
for every rotational Lie-algebra coordinate and every tangent vector. -/
theorem angularMomentum_differential (a : V) (p : P) (v : TangentSpace I p) :
    mfderiv I 𝓘(ℝ,ℝ) (fun q : P ↦ angularMomentum q a) p v =
      (canonicalEuclideanSymplectic 3).form.eval₂ p (infinitesimal a p) v := by
  change mfderiv I 𝓘(ℝ,ℝ) (fun q : P ↦ angularMomentum q a) p v =
    (canonicalEuclideanForm 3).eval₂ p (infinitesimal a p) v
  let u : P := v
  change (show P →L[ℝ] ℝ from mfderiv I 𝓘(ℝ,ℝ) (fun q : P ↦ angularMomentum q a) p) u =
    (canonicalEuclideanForm 3).eval₂ p (infinitesimal a p) u
  erw [mfderiv_eq_fderiv, (component_hasFDerivAt a p).fderiv, canonicalEuclideanForm_eval]
  simp only [standardFormValue, Fin.sum_univ_three, infinitesimal,
    componentD, bracketD, add_apply, sub_apply,
    smul_apply, smul_eq_mul]
  dsimp [cross, coord]
  ring

#print axioms angularMomentum
#print axioms angularMomentum_component
#print axioms angularMomentum_differential
end CannasHarness.Smooth.Ch22AngularMomentum
