import CannasHarness.Chapter16KahlerPotentialComplete
import CannasHarness.CodexAIGCDolbeault
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Group.Bounded

/-! Cannas17.4: actual Euclidean norm-square Stein potential, with
native strict positivity, genuine integrability and true exhaustion. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch17EuclideanSteinPotential
open Ch16ConstantLevi Ch16KahlerPotentialComplete
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def mulI : E →L[ℝ] E := (Complex.I • ContinuousLinearMap.id ℂ E).restrictScalars ℝ

@[simp] theorem mulI_apply (v : E) : mulI v = Complex.I • v := rfl

theorem mulI_square (v : E) : mulI (mulI v) = -v := by
  simp only [mulI_apply,smul_smul,Complex.I_mul_I,neg_one_smul]

def euclideanComplexStructure : AlmostComplexStructure E E := constantJ mulI mulI_square

def normSquare (x : E) : ℝ := ‖x‖^2

/-- The actual full second derivative of the true norm-square potential. -/
theorem normSquare_hessian (x u v : E) :
    fderiv ℝ (fderiv ℝ (normSquare (E := E))) x u v = 2 * (inner ℂ u v).re := by
  change fderiv ℝ (fderiv ℝ (fun y : E => ‖y‖^2)) x u v = _
  letI : InnerProductSpace ℝ E := InnerProductSpace.complexToReal
  have hD : fderiv ℝ (fun y : E => ‖y‖^2) = (2 : ℝ) • (innerSL ℝ (E := E)) := by
    simpa only [two_smul] using (fderiv_norm_sq (F := E))
  have hH := (((innerSL ℝ (E := E)).hasFDerivAt (x := x)).const_smul (2 : ℝ)).fderiv
  have hFirst := congrArg (fun g : E → E →L[ℝ] ℝ => fderiv ℝ g x u v) hD
  have hSecond := congrArg (fun H : E →L[ℝ] E →L[ℝ] ℝ => H u v) hH
  exact hFirst.trans hSecond

/-- Actual native real Levi form is the positive Euclidean norm square. -/
theorem normSquare_levi (x v : E) :
    Form.eval₂ (potentialForm euclideanComplexStructure normSquare) x v (mulI (E := E) v) = ‖v‖^2 := by
  calc
    Form.eval₂ (potentialForm euclideanComplexStructure normSquare) x v (mulI (E := E) v) =
        (1/4 : ℝ) * (-(fderiv ℝ (fderiv ℝ normSquare) x v) (mulI (mulI v)) +
          (fderiv ℝ (fderiv ℝ normSquare) x (mulI v)) (mulI v)) :=
      potential_pair mulI mulI_square normSquare x (contDiff_norm_sq ℂ).contDiffAt v (mulI v)
    _ = ‖v‖^2 := by
      rw [mulI_square,map_neg,neg_neg,normSquare_hessian,normSquare_hessian]
      have hs (w : E) : (inner ℂ w w).re = ‖w‖^2 := inner_self_eq_norm_sq (𝕜 := ℂ) w
      rw [hs,hs]
      simp only [mulI_apply,norm_smul,Complex.norm_I,one_mul]
      ring

/-- No positivity premise: strict plurisubharmonicity is constructed
from the actual first and second derivatives of norm square. -/
theorem normSquare_strictlyPlurisubharmonic :
    IsStrictlyPlurisubharmonic (euclideanComplexStructure (E := E)) normSquare := by
  refine ⟨(contDiff_norm_sq ℂ).contMDiff,?_⟩
  intro x v hv
  change 0 < Form.eval₂ (potentialForm euclideanComplexStructure normSquare) x v (mulI (E := E) v)
  rw [normSquare_levi]
  exact sq_pos_of_pos (norm_pos_iff.mpr hv)

omit [InnerProductSpace ℂ E] in
/-- Genuine norm-square exhaustion on every proper complex inner product
model; finite-dimensional complex Euclidean spaces supply properness. -/
theorem normSquare_exhaustion [ProperSpace E] :
    Tendsto (normSquare (E := E)) (cocompact E) atTop := by
  have h := (tendsto_norm_cocompact_atTop (E := E)).atTop_mul_atTop₀
    (tendsto_norm_cocompact_atTop (E := E))
  change Tendsto (fun x : E => ‖x‖^2) (cocompact E) atTop
  simpa only [pow_two] using h

/-- The actual standard complex structure has the genuine original
integrable-chart witness, here the identity chart on the whole C^n. -/
theorem euclideanComplexStructure_integrable (n : ℕ) :
    (euclideanComplexStructure (E := EuclideanSpace ℂ (Fin n))).IsIntegrable := by
  intro p
  refine ⟨n,OpenPartialHomeomorph.refl _,by simp,?_,?_,?_⟩
  · exact contMDiff_id.contMDiffOn
  · exact contMDiff_id.contMDiffOn
  · intro q _ v
    let D : EuclideanSpace ℂ (Fin n) →L[ℝ] EuclideanSpace ℂ (Fin n) :=
      mfderiv 𝓘(ℝ,EuclideanSpace ℂ (Fin n)) 𝓘(ℝ,EuclideanSpace ℂ (Fin n))
        (id : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)) q
    change D (mulI (E := EuclideanSpace ℂ (Fin n)) v) = Complex.I • D v
    have hD : D = ContinuousLinearMap.id ℝ (EuclideanSpace ℂ (Fin n)) := mfderiv_id
    rw [hD]
    rfl

/-- Actual native Stein Kahler structure on C^n with the explicit
norm-square potential; not merely an assumed Stein structure. -/
theorem euclidean_isStein (n : ℕ) :
    ∃ w : SymplecticForm (EuclideanSpace ℂ (Fin n)) (EuclideanSpace ℂ (Fin n)),
      w.form = potentialForm euclideanComplexStructure normSquare ∧
      IsStein euclideanComplexStructure w := by
  obtain ⟨w,hw,hK⟩ := proposition16_4 euclideanComplexStructure normSquare
    (euclideanComplexStructure_integrable n) normSquare_strictlyPlurisubharmonic
  exact ⟨w,hw,hK,normSquare,(contDiff_norm_sq ℂ).contMDiff,normSquare_exhaustion,hw⟩

#print axioms normSquare_hessian
#print axioms normSquare_levi
#print axioms normSquare_strictlyPlurisubharmonic
#print axioms normSquare_exhaustion
#print axioms euclideanComplexStructure_integrable
#print axioms euclidean_isStein
end CannasHarness.Smooth.Ch17EuclideanSteinPotential
