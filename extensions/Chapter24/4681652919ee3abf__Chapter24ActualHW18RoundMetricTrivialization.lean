import CannasHarness.Chapter24ActualHW18ReducedRoundHamiltonian

/-! The genuine round Gram operator in native tangent-bundle
trivializations is smooth even at both poles. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff InnerProductSpace
open Set Filter Function Bundle ContinuousLinearMap
namespace CannasHarness.Smooth.Ch24HW18

local instance roundMetricTrivFinrank : Fact (Module.finrank ℝ Ambient = 2 + 1) := ⟨by simp⟩
local notation "IS" => 𝓡 2
local notation "JA" => 𝓘(ℝ,Ambient)
local notation "JB" => 𝓘(ℝ,Model →L[ℝ] Ambient)
local notation "JD" => 𝓘(ℝ,DualModel)
local notation "JG" => 𝓘(ℝ,Model →L[ℝ] DualModel)

def roundTangentTrivialization (q₀ : Sphere) :=
  trivializationAt Model (TangentSpace IS) q₀

instance (q₀ : Sphere) : (roundTangentTrivialization q₀).IsLinear ℝ :=
  inferInstanceAs ((trivializationAt Model (TangentSpace IS) q₀).IsLinear ℝ)

def roundTangentLocal (q₀ q : Sphere) : Model →L[ℝ] Ambient :=
  (sphereInclusionDerivative q).comp ((roundTangentTrivialization q₀).symmL ℝ q)

private theorem ambientModelTangentCoordinates (x₀ x : Ambient) :
    (trivializationAt Ambient (TangentSpace JA) x₀).continuousLinearMapAt ℝ x =
      ContinuousLinearMap.id ℝ Ambient := by
  let e := trivializationAt Ambient (TangentSpace JA) x₀
  have hx : x ∈ e.baseSet := by
    change x ∈ (trivializationAt Ambient (TangentSpace JA) x₀).baseSet
    rw [TangentBundle.trivializationAt_baseSet]
    simp
  apply ContinuousLinearMap.ext
  intro u
  change e.continuousLinearMapAt ℝ x u = u
  rw [Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ e hx]
  exact congrArg Prod.snd
    (trivializationAt_model_space_apply (⟨x,u⟩ : TangentBundle JA Ambient) x₀)

theorem roundTangentLocal_smoothAt (q₀ : Sphere) : ContMDiffAt IS JB ∞ (roundTangentLocal q₀) q₀ := by
  let f : Sphere → Ambient := Subtype.val
  have hf : ContMDiffAt IS JA ∞ f q₀ := contMDiff_coe_sphere.contMDiffAt
  have h := hf.mfderiv_const (m := ∞) (by simp)
  have he : inTangentCoordinates IS JA id f (mfderiv IS JA f) q₀ = roundTangentLocal q₀ := by
    funext q
    unfold inTangentCoordinates ContinuousLinearMap.inCoordinates roundTangentLocal roundTangentTrivialization
    rw [ambientModelTangentCoordinates]
    apply ContinuousLinearMap.ext
    intro v
    rfl
  rwa [he] at h

def roundGramOfLinear (A : Model →L[ℝ] Ambient) : Model →L[ℝ] DualModel :=
  ((ContinuousLinearMap.compL ℝ Model Ambient ℝ).flip A).comp
    ((show Ambient →L[ℝ] Ambient →L[ℝ] ℝ from innerSL ℝ).comp A)

theorem roundGramOfLinear_apply (A : Model →L[ℝ] Ambient) (v w : Model) :
    roundGramOfLinear A v w = ⟪A v,A w⟫_ℝ := rfl

def roundGramLocal (q₀ q : Sphere) : Model →L[ℝ] DualModel :=
  roundGramOfLinear (roundTangentLocal q₀ q)

set_option maxHeartbeats 550000 in
theorem roundGramLocal_smoothAt (q₀ : Sphere) : ContMDiffAt IS JG ∞ (roundGramLocal q₀) q₀ := by
  let C : (Model →L[ℝ] Ambient) →L[ℝ] (Ambient →L[ℝ] ℝ) →L[ℝ] DualModel :=
    (ContinuousLinearMap.compL ℝ Model Ambient ℝ).flip
  let M : Ambient →L[ℝ] Ambient →L[ℝ] ℝ := innerSL ℝ
  have hA := roundTangentLocal_smoothAt q₀
  have hM : ContMDiffAt IS 𝓘(ℝ,Model →L[ℝ] Ambient →L[ℝ] ℝ) ∞
      (fun q => M.comp (roundTangentLocal q₀ q)) q₀ :=
    contMDiffAt_const.clm_comp hA
  have hCL : ContMDiff JB 𝓘(ℝ,(Ambient →L[ℝ] ℝ) →L[ℝ] DualModel) ∞ C :=
    (ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := Model →L[ℝ] Ambient)
      (F := (Ambient →L[ℝ] ℝ) →L[ℝ] DualModel) C).contMDiff
  change ContMDiffAt IS JG ∞
    (fun q => (C (roundTangentLocal q₀ q)).comp (M.comp (roundTangentLocal q₀ q))) q₀
  exact (hCL.contMDiffAt.comp q₀ hA).clm_comp hM

def roundCovectorLocal (q₀ : Sphere) (p : Phase) : DualModel :=
  (show DualModel from p.snd).comp ((roundTangentTrivialization q₀).symmL ℝ p.proj)

theorem roundCovectorLocal_smoothAt (p₀ : Phase) :
    ContMDiffAt PhaseI JD ∞ (roundCovectorLocal p₀.proj) p₀ := by
  have h := ((contMDiffAt_hom_bundle (id : Phase → Phase)).mp
    (contMDiffAt_id : ContMDiffAt PhaseI PhaseI ∞ id p₀)).2
  change ContMDiffAt PhaseI JD ∞
    (fun p : Phase => ContinuousLinearMap.inCoordinates Model (TangentSpace IS) ℝ (Bundle.Trivial Sphere ℝ)
      p₀.proj p.proj p₀.proj p.proj p.snd) p₀ at h
  have he : (fun p : Phase =>
      ContinuousLinearMap.inCoordinates Model (TangentSpace IS) ℝ (Bundle.Trivial Sphere ℝ)
        p₀.proj p.proj p₀.proj p.proj p.snd) = roundCovectorLocal p₀.proj := by
    funext p
    apply ContinuousLinearMap.ext
    intro v
    change (Bundle.Trivial.trivialization Sphere ℝ).continuousLinearMapAt ℝ p.proj
      (p.snd ((roundTangentTrivialization p₀.proj).symmL ℝ p.proj v)) =
      p.snd ((roundTangentTrivialization p₀.proj).symmL ℝ p.proj v)
    rw [Bundle.Trivial.continuousLinearMapAt_trivialization]
    rfl
  rwa [he] at h

#print axioms roundTangentLocal_smoothAt
#print axioms roundGramLocal_smoothAt
#print axioms roundCovectorLocal_smoothAt
end CannasHarness.Smooth.Ch24HW18
