import CannasHarness.Chapter24ActualHW18MeridianMomentCoordinates

/-! Smooth original meridian representatives and the genuine height-momentum
homeomorphism of the actual orbit quotient. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff Topology
open Bundle Function Filter
namespace CannasHarness.Smooth.Ch24HW18

local instance chapter24SmoothFinrank : Fact (Module.finrank ℝ Ambient = 2 + 1) := ⟨by simp⟩
local notation "I" => 𝓡 2
local notation "JR" => 𝓘(ℝ,ℝ)
local notation "JY" => 𝓘(ℝ,ℝ × ℝ)
local notation "JZ" => 𝓘(ℝ,Model)
local notation "JD" => 𝓘(ℝ,Model →L[ℝ] (ℝ × ℝ))
local notation "JI" => 𝓘(ℝ,(ℝ × ℝ) →L[ℝ] Model)
local notation "JK" => 𝓘(ℝ,(ℝ × ℝ) →L[ℝ] ℝ)
local notation "JP" => ModelWithCorners.prod 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ)

def meridianFrameTrivialization (t : AxialHeightDomain) :=
  trivializationAt Model (TangentSpace I) (bandMeridian t)

instance (t : AxialHeightDomain) : (meridianFrameTrivialization t).IsLinear ℝ :=
  inferInstanceAs ((trivializationAt _ _ (bandMeridian t)).IsLinear ℝ)

def meridianFrameLocal (t₀ t : AxialHeightDomain) : Model →L[ℝ] ℝ × ℝ :=
  (meridianFibreCoordinates t).comp ((meridianFrameTrivialization t₀).symmL ℝ (bandMeridian t))

private theorem pairModelTangentCoordinates (x₀ x : ℝ × ℝ) :
    (trivializationAt (ℝ × ℝ) (TangentSpace JY) x₀).continuousLinearMapAt ℝ x =
      ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
  let e := trivializationAt (ℝ × ℝ) (TangentSpace JY) x₀
  have hx : x ∈ e.baseSet := by
    change x ∈ (trivializationAt (ℝ × ℝ) (TangentSpace JY) x₀).baseSet
    rw [TangentBundle.trivializationAt_baseSet]
    simp
  apply ContinuousLinearMap.ext
  intro u
  change e.continuousLinearMapAt ℝ x u = u
  rw [Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ e hx]
  exact congrArg Prod.snd
    (trivializationAt_model_space_apply (⟨x,u⟩ : TangentBundle JY (ℝ × ℝ)) x₀)

theorem meridianFrameLocal_smoothAt (t₀ : AxialHeightDomain) :
    ContMDiffAt JR JD ∞ (meridianFrameLocal t₀) t₀ := by
  let f : AxialHeightDomain → Sphere → ℝ × ℝ := fun _ q => sphereYZ q
  have hf : ContMDiff ((JR).prod I) JY ∞ (Function.uncurry f) :=
    sphereYZ_smooth.comp contMDiff_snd
  have hd := (hf.contMDiffAt (x := (t₀,bandMeridian t₀))).mfderiv
    f bandMeridian bandMeridian_smooth.contMDiffAt (by simp)
  have hD : (fun t : AxialHeightDomain => mfderiv I JY (f t) (bandMeridian t)) =
      meridianFibreCoordinates := funext (fun t => sphereYZ_mfderiv (bandMeridian t))
  rw [hD] at hd
  have hL : inTangentCoordinates I JY bandMeridian (fun t => f t (bandMeridian t))
      meridianFibreCoordinates t₀ = meridianFrameLocal t₀ := by
    funext t
    unfold inTangentCoordinates ContinuousLinearMap.inCoordinates meridianFrameLocal meridianFrameTrivialization
    rw [pairModelTangentCoordinates]
    apply ContinuousLinearMap.ext
    intro v
    rfl
  rw [hL] at hd
  exact hd

def meridianFrameLocalCLE (t₀ t : AxialHeightDomain)
    (ht : bandMeridian t ∈ (meridianFrameTrivialization t₀).baseSet) :
    Model ≃L[ℝ] ℝ × ℝ :=
  (((meridianFrameTrivialization t₀).continuousLinearEquivAt ℝ (bandMeridian t) ht).symm).trans
    (meridianFibreCLE t)

theorem meridianFrameLocalCLE_coe (t₀ t : AxialHeightDomain)
    (ht : bandMeridian t ∈ (meridianFrameTrivialization t₀).baseSet) :
    (meridianFrameLocalCLE t₀ t ht : Model →L[ℝ] ℝ × ℝ) = meridianFrameLocal t₀ t := rfl

def meridianCoheightSection (t : AxialHeightDomain) : TangentBundle I Sphere :=
  Bundle.TotalSpace.mk' Model (bandMeridian t) (meridianCoheightVector t)

theorem meridianCoheightSection_smooth :
    ContMDiff JR (I).tangent ∞ meridianCoheightSection := by
  intro t₀
  apply (contMDiffAt_totalSpace (IB := I)).2
  refine ⟨bandMeridian_smooth.contMDiffAt,?_⟩
  let e := meridianFrameTrivialization t₀
  have ht₀ : bandMeridian t₀ ∈ e.baseSet :=
    mem_baseSet_trivializationAt _ _ _
  let A := meridianFrameLocalCLE t₀ t₀ ht₀
  have hA : (A : Model →L[ℝ] ℝ × ℝ) = meridianFrameLocal t₀ t₀ :=
    meridianFrameLocalCLE_coe t₀ t₀ ht₀
  let invMap : (Model →L[ℝ] ℝ × ℝ) → ((ℝ × ℝ) →L[ℝ] Model) := ContinuousLinearMap.inverse
  have hi : ContMDiffAt JD JI ∞ invMap (meridianFrameLocal t₀ t₀) := by
    rw [← hA]
    exact (contDiffAt_map_inverse A).contMDiffAt
  have hid : ContMDiffAt JR JI ∞ (invMap ∘ meridianFrameLocal t₀) t₀ :=
    hi.comp t₀ (meridianFrameLocal_smoothAt t₀)
  have hv : ContMDiffAt JR JZ ∞ (fun t => (invMap (meridianFrameLocal t₀ t)) (0,1)) t₀ :=
    hid.clm_apply contMDiffAt_const
  refine hv.congr_of_eventuallyEq ?_
  have he : ∀ᶠ t in 𝓝 t₀, bandMeridian t ∈ e.baseSet :=
    (bandMeridian_smooth.continuous.continuousAt (x := t₀))
      (e.open_baseSet.mem_nhds ht₀)
  filter_upwards [he] with t ht
  change (e (meridianCoheightSection t)).2 =
    ContinuousLinearMap.inverse (meridianFrameLocal t₀ t) (0,1)
  rw [← meridianFrameLocalCLE_coe t₀ t ht, ContinuousLinearMap.inverse_equiv]
  change (e (meridianCoheightSection t)).2 =
    (e.continuousLinearEquivAt ℝ (bandMeridian t) ht) (meridianCoheightVector t)
  rw [e.coe_continuousLinearEquivAt_eq ht,Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ e ht]
  rfl

set_option maxHeartbeats 400000 in
theorem meridianCotangentPoint_smooth (j : ℝ) :
    ContMDiff JP PhaseI ∞ (fun p : AxialHeightDomain × ℝ => meridianCotangentPoint p.1 j p.2) := by
  intro x
  apply (contMDiffAt_hom_bundle (fun p : AxialHeightDomain × ℝ => meridianCotangentPoint p.1 j p.2)).2
  refine ⟨(bandMeridian_smooth.comp contMDiff_fst).contMDiffAt,?_⟩
  let L : AxialHeightDomain × ℝ → (ℝ × ℝ) →L[ℝ] ℝ := fun p =>
    (j / axialRadius p.1.val) • ContinuousLinearMap.fst ℝ ℝ ℝ + p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hri : ContMDiff JP JR ∞ (fun p : AxialHeightDomain × ℝ => (axialRadius p.1.val)⁻¹) :=
    (axialRadius_smooth.comp contMDiff_fst).inv₀ (fun p => (axialRadius_positive p.1).ne')
  have hq : ContMDiff JP JR ∞ (fun p : AxialHeightDomain × ℝ => j / axialRadius p.1.val) := by
    simp_rw [div_eq_mul_inv]
    change ContMDiff JP JR ∞ (fun p : AxialHeightDomain × ℝ => j • (axialRadius p.1.val)⁻¹)
    have hj : ContMDiff JP JR ∞ (fun _ : AxialHeightDomain × ℝ => j) := contMDiff_const
    exact hj.smul hri
  have hL : ContMDiff JP JK ∞ L :=
    (hq.smul contMDiff_const).add (contMDiff_snd.smul contMDiff_const)
  have hD : ContMDiffAt JP JD ∞ (meridianFrameLocal x.1 ∘ Prod.fst) x :=
    (meridianFrameLocal_smoothAt x.1).comp x contMDiff_fst.contMDiffAt
  change ContMDiffAt JP 𝓘(ℝ,DualModel) ∞
    (fun p : AxialHeightDomain × ℝ =>
      ContinuousLinearMap.inCoordinates Model (TangentSpace I) ℝ (Bundle.Trivial Sphere ℝ)
        (bandMeridian x.1) (bandMeridian p.1) (bandMeridian x.1) (bandMeridian p.1)
        ((L p).comp (meridianFibreCoordinates p.1))) x
  refine (hL.contMDiffAt.clm_comp hD).congr_of_eventuallyEq ?_
  exact Filter.Eventually.of_forall fun p => by
    apply ContinuousLinearMap.ext
    intro v
    change (Bundle.Trivial.trivialization Sphere ℝ).continuousLinearMapAt ℝ (bandMeridian p.1)
      ((L p) (meridianFrameLocal x.1 p.1 v)) = (L p) (meridianFrameLocal x.1 p.1 v)
    rw [Bundle.Trivial.continuousLinearMapAt_trivialization]
    rfl

theorem meridianSliceHeight_continuous {j : ℝ} (hj : j ≠ 0) :
    Continuous (meridianSliceHeight (hj := hj)) :=
  continuous_snd.comp (toAxialCoordinates_smooth.continuous.comp
    ((pendulumLevelBase_continuous hj).comp continuous_subtype_val))

theorem meridianCoheight_continuous {j : ℝ} (hj : j ≠ 0) :
    Continuous (meridianCoheight (hj := hj)) := by
  let b : ActualMeridianSlice hj → Sphere := fun p => p.val.val.proj
  let v : ActualMeridianSlice hj → Model := fun p => meridianCoheightVector (meridianSliceHeight p)
  have hΦ : Continuous (fun p : ActualMeridianSlice hj => p.val.val) :=
    continuous_subtype_val.comp continuous_subtype_val
  have hv : Continuous (fun p => Bundle.TotalSpace.mk' Model (E := TangentSpace I) (b p) (v p)) := by
    have h : (fun p => Bundle.TotalSpace.mk' Model (E := TangentSpace I) (b p) (v p)) =
        meridianCoheightSection ∘ meridianSliceHeight := by
      funext p
      exact Bundle.TotalSpace.ext (meridianSlice_project p) HEq.rfl
    rw [h]
    exact meridianCoheightSection_smooth.continuous.comp (meridianSliceHeight_continuous hj)
  have hEval := Continuous.clm_bundle_apply (E₁ := TangentSpace I) (E₂ := Bundle.Trivial Sphere ℝ)
    (b := b) (v := v) (ϕ := fun p : ActualMeridianSlice hj => p.val.val.snd) hΦ hv
  rw [continuous_iff_continuousAt]
  intro p
  exact ((FiberBundle.continuousAt_totalSpace ℝ _).mp (hEval.continuousAt (x := p))).2

def actualMeridianHeightMomentumHomeomorph {j : ℝ} (hj : j ≠ 0) :
    ActualMeridianSlice hj ≃ₜ AxialHeightDomain × ℝ where
  toEquiv := actualMeridianHeightMomentumEquiv hj
  continuous_toFun := (meridianSliceHeight_continuous hj).prodMk (meridianCoheight_continuous hj)
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact (meridianCotangentPoint_smooth j).continuous

def actualPendulumReducedHeightMomentum {j : ℝ} (hj : j ≠ 0) :
    ActualPendulumOrbit j ≃ₜ AxialHeightDomain × ℝ :=
  (actualPendulumOrbitMeridian hj).trans (actualMeridianHeightMomentumHomeomorph hj)

#print axioms meridianFrameLocal_smoothAt
#print axioms meridianCoheightSection_smooth
#print axioms meridianCotangentPoint_smooth
#print axioms actualPendulumReducedHeightMomentum
end CannasHarness.Smooth.Ch24HW18
