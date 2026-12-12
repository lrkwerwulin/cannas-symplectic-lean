import CannasHarness.Chapter11HoferNativeReebProjection
import CannasHarness.Chapter16LocalExteriorCalculus
import CannasHarness.Chapter27ActualLocalPullbackSmooth

/-! Hofer cutoff energy for an actual smooth map defined on an open
cylindrical chart domain. No supplied exterior derivative, derivative
identification, holomorphic-curve existence, or Reeb orbit. The signs
are for the ordered domain orientation (∂s,∂t) and J∂s=∂t. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1300000
noncomputable section
open scoped ContDiff Manifold
open Set
namespace CannasHarness.Smooth.Ch11HoferEnergy
open Ch16LocalExteriorCalculus Ch27ActualPullback

private theorem model_d_one_pair
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (B : X → X [⋀^Fin 1]→L[ℝ]ℝ) (z v w : X) :
    extDeriv B z ![v,w] = (fderiv ℝ B z v) ![w] - (fderiv ℝ B z w) ![v] := by
  rw [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_two]
  have h0 : Fin.removeNth (0 : Fin 2) ![v,w] = ![w] := by funext i; fin_cases i; rfl
  have h1 : Fin.removeNth (1 : Fin 2) ![v,w] = ![v] := by funext i; fin_cases i; rfl
  rw [h0,h1]
  change (1 : ℤ) • ((fderiv ℝ B z v) ![w]) + (-1 : ℤ) • ((fderiv ℝ B z w) ![v]) = _
  simp [sub_eq_add_neg]

/-- The actual Leibniz rule on two tangent inputs, for a variable scalar
multiplier of an ordinary native one-form in the normed-space model. -/
theorem actual_cutoff_one_form_leibniz
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (c : X→ℝ) (B : X → X [⋀^Fin 1]→L[ℝ]ℝ) (z v w : X)
    (hc : DifferentiableAt ℝ c z) (hB : DifferentiableAt ℝ B z) :
    Form.eval₂ (Form.exteriorDerivative fun x=>c x • B x) z v w =
      fderiv ℝ c z v * Form.eval₁ B z w - fderiv ℝ c z w * Form.eval₁ B z v +
        c z * Form.eval₂ (Form.exteriorDerivative B) z v w := by
  let ev : (X [⋀^Fin 2]→L[ℝ]ℝ)→ℝ := fun D=>D ![v,w]
  let W : X → X [⋀^Fin 1]→L[ℝ]ℝ := fun x=>c x • B x
  have hW := congrArg ev (exteriorDerivative_model (E:=X) W z)
  have hB' := congrArg ev (exteriorDerivative_model (E:=X) B z)
  change ev (Form.exteriorDerivative W z) =
    fderiv ℝ c z v * (B z) ![w] - fderiv ℝ c z w * (B z) ![v] +
      c z * ev (Form.exteriorDerivative B z)
  rw [hW,hB']
  change extDeriv (fun x=>c x • B x) z ![v,w] =
    fderiv ℝ c z v * (B z) ![w] - fderiv ℝ c z w * (B z) ![v] +
      c z * extDeriv B z ![v,w]
  rw [model_d_one_pair, model_d_one_pair, fderiv_fun_smul hc hB]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  ring

abbrev CylinderModel : Type := ℝ × ℝ

def domainS : CylinderModel := (1,0)
def domainT : CylinderModel := (0,1)
local notation "P" => CylinderModel
local notation "IP" => 𝓘(ℝ,P)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)

def actualCutoffPullback (α : Form E M 1) (u : P→M) (a : P→ℝ) (φ : ℝ→ℝ) :
    Form P P 1 :=
  fun z=>φ (a z) • (Form.pullback (E:=P) u α) z

/-- d((φ∘a)u*α) on the genuine ordered domain tangent vectors. -/
def actualHoferDensity (α : Form E M 1) (u : P→M) (a : P→ℝ) (φ : ℝ→ℝ) (z : P) : ℝ :=
  Form.eval₂ (Form.exteriorDerivative (actualCutoffPullback α u a φ)) z domainS domainT

/-- The component equations of the cylindrical Cauchy–Riemann equation
on this ordered domain chart. J need only be evaluated on the contact
plane at u(z) in the identities and inequalities below. -/
structure CylindricalCRAt (α : Form E M 1) (R : SmoothVectorField E M) (J : E→E)
    (u : P→M) (a : P→ℝ) (z : P) : Prop where
  real_s : fderiv ℝ a z domainS = Form.eval₁ α (u z) (mfderiv IP IE u z domainT)
  real_t : fderiv ℝ a z domainT = -Form.eval₁ α (u z) (mfderiv IP IE u z domainS)
  horizontal_t : reebProjection α R (u z) (mfderiv IP IE u z domainT) =
    J (reebProjection α R (u z) (mfderiv IP IE u z domainS))

/-- The true cutoff differential, in both slots, for a native smooth
map from any open subset. No global map smoothness outside U is used. -/
theorem actual_cutoff_pullback_exterior_pair
    (α : Form E M 1) (hα : α.IsSmooth) (u : P→M)
    {U : Set P} (hU : IsOpen U) (hu : ContMDiffOn IP IE ∞ u U)
    (a : P→ℝ) (φ : ℝ→ℝ) (z : P) (hz : z∈U)
    (ha : DifferentiableAt ℝ a z) (hφ : DifferentiableAt ℝ φ (a z)) (v w : P) :
    Form.eval₂ (Form.exteriorDerivative (actualCutoffPullback α u a φ)) z v w =
      deriv φ (a z) *
        (fderiv ℝ a z v * Form.eval₁ α (u z) (mfderiv IP IE u z w) -
         fderiv ℝ a z w * Form.eval₁ α (u z) (mfderiv IP IE u z v)) +
      φ (a z) * Form.eval₂ (Form.exteriorDerivative α) (u z)
        (mfderiv IP IE u z v) (mfderiv IP IE u z w) := by
  let B : P → P [⋀^Fin 1]→L[ℝ]ℝ := Form.pullback (E:=P) u α
  let c : P→ℝ := fun x=>φ (a x)
  have hB : DifferentiableAt ℝ B z :=
    (actual_local_pullback_contDiffAt α hα u hU hu z hz).differentiableAt (by simp)
  have hc : DifferentiableAt ℝ c z := hφ.comp z ha
  have hd : fderiv ℝ c z =
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (deriv φ (a z))).comp (fderiv ℝ a z) :=
    ((hφ.hasDerivAt.hasFDerivAt).comp z ha.hasFDerivAt).fderiv
  have hcoord (x : P) : fderiv ℝ c z x = fderiv ℝ a z x * deriv φ (a z) := by
    rw [hd, ContinuousLinearMap.comp_apply,ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.id_apply,smul_eq_mul]
  have hB₁ (x : P) : Form.eval₁ B z x = Form.eval₁ α (u z) (mfderiv IP IE u z x) := by
    change (α (u z)) (fun i=>(mfderiv IP IE u z) (![x] i)) =
      (α (u z)) ![mfderiv IP IE u z x]
    congr 1
    funext i
    fin_cases i
    rfl
  have hB₂ : Form.eval₂ (Form.exteriorDerivative B) z v w =
      Form.eval₂ (Form.exteriorDerivative α) (u z) (mfderiv IP IE u z v) (mfderiv IP IE u z w) := by
    have h := exteriorDerivative_pullback_onOpen u hU hu α hα z hz
    change Form.exteriorDerivative B z = _ at h
    unfold Form.eval₂
    rw [h]
    change (Form.exteriorDerivative α (u z)) (fun i=> (mfderiv IP IE u z) (![v,w] i)) =
      (Form.exteriorDerivative α (u z)) ![mfderiv IP IE u z v, mfderiv IP IE u z w]
    congr 1
    funext i
    fin_cases i <;> rfl
  change Form.eval₂ (Form.exteriorDerivative (fun x=>c x • B x)) z v w = _
  rw [actual_cutoff_one_form_leibniz c B z v w hc hB, hcoord, hcoord, hB₁, hB₁, hB₂]
  change _ + φ (a z) * _ = _
  ring

/-- Exact non-formal-symbolic energy decomposition on the cylindrical
CR locus, with the square and horizontal terms both explicit. -/
theorem actual_hofer_density_identity
    (α : Form E M 1) (hα : α.IsSmooth) (R : SmoothVectorField E M)
    (hR : IsReebVectorField α R) (J : E→E) (u : P→M)
    {U : Set P} (hU : IsOpen U) (hu : ContMDiffOn IP IE ∞ u U)
    (a : P→ℝ) (φ : ℝ→ℝ) (z : P) (hz : z∈U)
    (ha : DifferentiableAt ℝ a z) (hφ : DifferentiableAt ℝ φ (a z))
    (hCR : CylindricalCRAt α R J u a z) :
    actualHoferDensity α u a φ z =
      deriv φ (a z) * ((fderiv ℝ a z domainS)^2 + (fderiv ℝ a z domainT)^2) +
      φ (a z) * Form.eval₂ (Form.exteriorDerivative α) (u z)
        (reebProjection α R (u z) (mfderiv IP IE u z domainS))
        (J (reebProjection α R (u z) (mfderiv IP IE u z domainS))) := by
  have hT : Form.eval₁ α (u z) (mfderiv IP IE u z domainS) = -fderiv ℝ a z domainT := by
    rw [hCR.real_t, neg_neg]
  unfold actualHoferDensity
  rw [actual_cutoff_pullback_exterior_pair α hα u hU hu a φ z hz ha hφ,
    ← hCR.real_s, hT,
    exterior_eq_on_reeb_projected_pair α R hR (u z), hCR.horizontal_t]
  ring

/-- Pointwise nonnegativity for any nonnegative monotone cutoff and
any dα-tame horizontal J, without assuming the sign of the density. -/
theorem actual_hofer_density_nonnegative
    (α : Form E M 1) (hα : α.IsSmooth) (R : SmoothVectorField E M)
    (hR : IsReebVectorField α R) (J : E→E) (u : P→M)
    {U : Set P} (hU : IsOpen U) (hu : ContMDiffOn IP IE ∞ u U)
    (a : P→ℝ) (φ : ℝ→ℝ) (z : P) (hz : z∈U)
    (ha : DifferentiableAt ℝ a z) (hφ : DifferentiableAt ℝ φ (a z))
    (hCR : CylindricalCRAt α R J u a z)
    (hφ0 : 0≤φ (a z)) (hφd : 0≤deriv φ (a z))
    (hJ : ∀ v : E, Form.eval₁ α (u z) v=0 →
      0≤Form.eval₂ (Form.exteriorDerivative α) (u z) v (J v)) :
    0≤actualHoferDensity α u a φ z := by
  rw [actual_hofer_density_identity α hα R hR J u hU hu a φ z hz ha hφ hCR]
  exact add_nonneg (mul_nonneg hφd (add_nonneg (sq_nonneg _) (sq_nonneg _)))
    (mul_nonneg hφ0 (hJ _ (reebProjection_in_contact_plane α R hR _ _)))

#print axioms actual_cutoff_one_form_leibniz
#print axioms actual_cutoff_pullback_exterior_pair
#print axioms actual_hofer_density_identity
#print axioms actual_hofer_density_nonnegative
end CannasHarness.Smooth.Ch11HoferEnergy
