import CannasHarness.CodexAIGCChapter21SphereRoundArea

/-! Cannas da Silva §21.4, PDF 137:b009 and PDF 58:b002:
the outward round area as a native continuous alternating two-form,
and dimension-two coordinate closedness. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch21SphereRotation
open Metric Ch18Pendulum ContinuousAlternatingMap

private def coordWedge (i j : Fin 3) : Ambient [⋀^Fin 2]→L[ℝ] ℝ :=
  alternatizeUncurryFin ((EuclideanSpace.proj i : Ambient →L[ℝ] ℝ).smulRight
    (ofSubsingleton ℝ Ambient ℝ (0 : Fin 1) (EuclideanSpace.proj j)))

private theorem coordWedge_eval (i j : Fin 3) (a b : Ambient) :
    coordWedge i j ![a, b] = a i * b j - b i * a j := by
  rw [coordWedge, alternatizeUncurryFin_apply, Fin.sum_univ_two]
  simp [Fin.removeNth, sub_eq_add_neg]

/-- Ambient scalar triple product with the base point in the first slot. -/
def ambientRoundArea : Form Ambient Ambient 2 := fun x ↦
  x 0 • coordWedge 1 2 + x 1 • coordWedge 2 0 + x 2 • coordWedge 0 1

/-- The actual pullback to the native sphere. -/
def sphereRoundForm : Form Model Sphere 2 :=
  Form.pullback (fun x : Sphere ↦ x.val) ambientRoundArea

theorem sphereRoundForm_eval (x : Sphere) (v w : TangentSpace (𝓡 2) x) :
    Form.eval₂ sphereRoundForm x v w = roundArea x v w := by
  change (ambientRoundArea x.val) (spherePush x ∘ ![v, w]) = _
  have he : (spherePush x : TangentSpace (𝓡 2) x → Ambient) ∘ ![v,w] =
      ![spherePush x v, spherePush x w] := by
    funext i; fin_cases i <;> rfl
  have heq := congrArg (fun u : Fin 2 → Ambient ↦
    (show Ambient [⋀^Fin 2]→L[ℝ] ℝ from ambientRoundArea x.val) u) he
  refine heq.trans ?_
  simp only [ambientRoundArea, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply, coordWedge_eval, smul_eq_mul]
  dsimp [roundArea]
  ring

/-- Any native coordinate three-form on a 2-dimensional chart is zero. -/
private theorem threeForm_zero (A : Model [⋀^Fin 3]→L[ℝ] ℝ) : A = 0 := by
  ext v
  change A.toAlternatingMap v = 0
  apply AlternatingMap.map_linearDependent
  intro h
  have hd := h.fintype_card_le_finrank
  norm_num [Model] at hd

theorem sphereRoundForm_closed : sphereRoundForm.IsClosed := by
  intro p y hy
  exact threeForm_zero _

/-- Contraction with the actual generator on the bundled area has the printed positive sign. -/
theorem sphereRoundForm_axialGenerator (x : Sphere) (w : TangentSpace (𝓡 2) x) :
    Form.eval₂ sphereRoundForm x (axialGenerator x) w =
      mfderiv (𝓡 2) 𝓘(ℝ, ℝ) height x w :=
  (sphereRoundForm_eval x _ w).trans (roundArea_axialGenerator x w)

local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 + 1))) = 2 + 1) :=
  ⟨by simp⟩

theorem sphereRoundForm_nondegenerate : sphereRoundForm.IsNondegenerate := by
  intro x v hv
  let a := spherePush x v
  let b : Ambient := WithLp.toLp 2 ![
    x.val 1 * a 2 - x.val 2 * a 1,
    x.val 2 * a 0 - x.val 0 * a 2,
    x.val 0 * a 1 - x.val 1 * a 0]
  have hb : b ∈ (ℝ ∙ x.val)ᗮ := by
    apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
    simp [b]
    ring
  rw [← range_mfderiv_coe_sphere (n := 2) x] at hb
  obtain ⟨w, hw⟩ := hb
  change spherePush x w = b at hw
  have ha : a ∈ (ℝ ∙ x.val)ᗮ := by
    rw [← range_mfderiv_coe_sphere (n := 2) x]
    exact ⟨v, rfl⟩
  have had := Submodule.mem_orthogonal_singleton_iff_inner_right.mp ha
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three] at had
  have hd : x.val 0 * a 0 + x.val 1 * a 1 + x.val 2 * a 2 = 0 := by
    simpa [mul_comm] using had
  have hu : x.val 0 ^ 2 + x.val 1 ^ 2 + x.val 2 ^ 2 = 1 := by
    have h := congrArg (fun r : ℝ ↦ r ^ 2) (mem_sphere_zero_iff_norm.mp x.property)
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h
    simpa only [Real.norm_eq_abs, sq_abs, one_pow] using h
  have hz := (sphereRoundForm_eval x v w).symm.trans (hv w)
  change x.val 0 * (a 1 * spherePush x w 2 - a 2 * spherePush x w 1) +
    x.val 1 * (a 2 * spherePush x w 0 - a 0 * spherePush x w 2) +
    x.val 2 * (a 0 * spherePush x w 1 - a 1 * spherePush x w 0) = 0 at hz
  rw [hw] at hz
  have hsum : (a 0)^2 + (a 1)^2 + (a 2)^2 = 0 := by
    calc
      _ = ((a 0)^2 + (a 1)^2 + (a 2)^2) *
          (x.val 0 ^ 2 + x.val 1 ^ 2 + x.val 2 ^ 2) := by rw [hu, mul_one]
      _ = (x.val 0 * a 0 + x.val 1 * a 1 + x.val 2 * a 2)^2 +
          (x.val 0 * (a 1 * b 2 - a 2 * b 1) +
           x.val 1 * (a 2 * b 0 - a 0 * b 2) +
           x.val 2 * (a 0 * b 1 - a 1 * b 0)) := by
        dsimp [b]
        ring
      _ = 0 := by rw [hd, hz]; norm_num
  have ha0 : a = 0 := by
    ext i
    fin_cases i
    · change a 0 = 0; nlinarith only [hsum, sq_nonneg (a 0), sq_nonneg (a 1), sq_nonneg (a 2)]
    · change a 1 = 0; nlinarith only [hsum, sq_nonneg (a 0), sq_nonneg (a 1), sq_nonneg (a 2)]
    · change a 2 = 0; nlinarith only [hsum, sq_nonneg (a 0), sq_nonneg (a 1), sq_nonneg (a 2)]
  apply mfderiv_coe_sphere_injective (n := 2) x
  change spherePush x v = spherePush x 0
  rw [_root_.map_zero]
  exact ha0

#print axioms sphereRoundForm_nondegenerate

#print axioms sphereRoundForm
#print axioms sphereRoundForm_eval
#print axioms sphereRoundForm_closed
#print axioms sphereRoundForm_axialGenerator
end CannasHarness.Smooth.Ch21SphereRotation
