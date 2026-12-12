import CannasHarness.Chapter30ActualCrossWindowSliceFormTransport
import CannasHarness.Chapter30ActualOpenSmoothPartialInverse

/-! Different original native windows: the anchored smooth branch
is a local C∞ diffeomorphism of the two actual literal reduced
slices and identifies their actual signed forms. The IFT uses
actual nondegeneracy and dimensions from the true windows. No
global orbital smooth structure or volume assertion is made. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
noncomputable section
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualCrossWindow
open Ch30FiniteCoverVolume Ch30NativeOpenInverse Ch30ActualNativeOrbitWindow Ch30ActualSliceLevelAtlas

section LocalInverse
variable {K₁ K₂ L₁ L₂ : Type*}
  [NormedAddCommGroup K₁] [NormedSpace ℝ K₁] [FiniteDimensional ℝ K₁]
  [TopologicalSpace L₁] [ChartedSpace K₁ L₁] [IsManifold 𝓘(ℝ,K₁) ∞ L₁]
  [NormedAddCommGroup K₂] [NormedSpace ℝ K₂] [FiniteDimensional ℝ K₂]
  [TopologicalSpace L₂] [ChartedSpace K₂ L₂] [IsManifold 𝓘(ℝ,K₂) ∞ L₂]
local notation "IK₁" => 𝓘(ℝ,K₁)
local notation "IK₂" => 𝓘(ℝ,K₂)

/-- The form identity is genuine on the open source. It implies
the tangent map is injective and hence, in the actual equal
dimensions, invertible. Apply the native local inverse theorem. -/
theorem actual_open_signed_pullback_is_localDiffeomorph
    (U : Opens L₁) (f : U→L₂) (hf : ContMDiff IK₁ IK₂ ∞ f)
    (β₁ : SymplecticForm K₁ L₁) (β₂ : Form K₂ L₂ 2)
    (hForm : Form.pullback (E:=K₁) f β₂ =
      Form.pullback (E:=K₁) (Subtype.val : U→L₁) β₁.form)
    (hDim : Module.finrank ℝ K₁=Module.finrank ℝ K₂) :
    IsLocalDiffeomorph IK₁ IK₂ ∞ f := by
  letI : CompleteSpace K₁ := FiniteDimensional.complete ℝ K₁
  have hi : IsLocalDiffeomorph IK₁ IK₁ ∞ (Subtype.val : U→L₁) := by
    intro x
    let P := actualNativeOpenInclusionPartial (E:=K₁) U x
    have h : x∈P.source := by
      rw [actual_native_open_inclusion_partial_source (E:=K₁)]
      exact mem_univ _
    exact ⟨P,h,fun _ _=>rfl⟩
  have hn := (actual_native_local_diff_pullback_isSymplectic (Subtype.val : U→L₁) hi β₁).2.2
  intro z
  let L : K₁→L[ℝ]K₂ := mfderiv IK₁ IK₂ f z
  have h0 (x : K₁) (hx : L x=0) : x=0 := by
    apply hn z x
    intro y
    rw [←hForm,actual_cover_native_form_pullback_eval₂]
    change Form.eval₂ β₂ (f z) (L x) (L y)=0
    rw [hx]
    exact (β₂ (f z)).map_coord_zero (0:Fin 2) rfl
  have hI : Injective L.toLinearMap := (injective_iff_map_eq_zero L.toLinearMap).mpr h0
  have hSurj : Surjective L.toLinearMap := LinearMap.range_eq_top.mp
    (Submodule.eq_top_of_finrank_eq ((LinearMap.finrank_range_of_inj hI).trans hDim))
  let J : K₁≃L[ℝ]K₂ := (LinearEquiv.ofBijective L.toLinearMap ⟨hI,hSurj⟩).toContinuousLinearEquiv
  have hJ : HasMFDerivAt IK₁ IK₂ f z J.toContinuousLinearMap :=
    (hf.mdifferentiableAt (by simp)).hasMFDerivAt
  obtain ⟨C,hz,_,hEq⟩ := exists_actual_native_open_partial_inverse f isOpen_univ (mem_univ z)
    hf.contMDiffOn J hJ
  exact ⟨C,hz,hEq.symm⟩

end LocalInverse

section Original
variable {G D B₁ B₂ X₁ X₂ M : Type*} [CommGroup G]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [TopologicalSpace G] [ChartedSpace D G]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace X₁] [ChartedSpace B₁ X₁] [IsManifold 𝓘(ℝ,B₁) ∞ X₁]
  [NormedAddCommGroup B₂] [NormedSpace ℝ B₂] [FiniteDimensional ℝ B₂]
  [TopologicalSpace X₂] [ChartedSpace B₂ X₂] [IsManifold 𝓘(ℝ,B₂) ∞ X₂]
  {n : ℕ} [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M]
local notation "ID" => 𝓘(ℝ,D)
local notation "ES" => RealCoordinates (2*n)
local notation "TD" => (D→L[ℝ]ℝ)
local notation "K₁S" => ActualStandardLevelCoordinates B₁ TD
local notation "K₂S" => ActualStandardLevelCoordinates B₂ TD
local notation "IK₁" => 𝓘(ℝ,K₁S)
local notation "IK₂" => 𝓘(ℝ,K₂S)

/-- From actual original windows and two representatives of one
orbit at the identical literal value, obtain a genuine local
reduced symplectic transition with the same full ambient
stabilizers, not their effective quotients. -/
theorem exists_actual_cross_window_literal_symplectic_overlap
    {ψ : SmoothAction D G ES M} {w : SymplecticForm ES M} (hω : ψ.IsSymplectic w)
    (μ : M→TD) (hμ : IsMomentMap ψ w μ)
    (hmul : ContMDiff ((ID).prod (ID)) ID ∞ (fun t : G×G=>t.1*t.2))
    (W₁ : ActualNativeMomentWindow (D:=D) (E:=ES) ψ B₁ X₁)
    (W₂ : ActualNativeMomentWindow (D:=D) (E:=ES) ψ B₂ X₂)
    (c : TD) (u : W₁.Level μ c) (v : W₂.Level μ c) (g : G)
    (hAnchor : ψ.action g (W₁.levelAnchor μ c u)=W₂.levelAnchor μ c v) :
    letI := W₁.levelChart μ c hμ hmul
    letI := W₂.levelChart μ c hμ hmul
    ∃ A : ActualCrossWindowPhaseLift (K₁:=K₁S) (K₂:=K₂S)
        ψ (W₁.levelAnchor μ c) (W₂.levelAnchor μ c) g u v,
      IsLocalDiffeomorph IK₁ IK₂ ∞ A.lift ∧
      Form.pullback (E:=K₁S) A.lift (Form.pullback (E:=K₂S) (W₂.levelAnchor μ c) w.form) =
        Form.pullback (E:=K₁S) (Subtype.val : A.domain→W₁.Level μ c)
          (Form.pullback (E:=K₁S) (W₁.levelAnchor μ c) w.form) ∧
      ∀ z : A.domain,
        ψ.stabilizer (W₂.levelAnchor μ c (A.lift z))=ψ.stabilizer (W₁.levelAnchor μ c z.val) ∧
        W₂.levelAnchor μ c (A.lift z)∈ψ.orbit (W₁.levelAnchor μ c z.val) := by
  letI := W₁.levelChart μ c hμ hmul
  letI := W₂.levelChart μ c hμ hmul
  letI := W₁.levelIsManifold μ c hμ hmul
  letI := W₂.levelIsManifold μ c hμ hmul
  obtain ⟨A⟩ := exists_actual_cross_window_literal_phase_lift μ hμ hmul W₁ W₂ c u v g hAnchor
  obtain ⟨_,hβ₁,_⟩ := W₁.canonical_level_symplectic_and_product μ c hμ hmul hω
  obtain ⟨hb₂,_,hP₂⟩ := W₂.canonical_level_symplectic_and_product μ c hμ hmul hω
  let β₁ : SymplecticForm K₁S (W₁.Level μ c) :=
    ⟨Form.pullback (E:=K₁S) (W₁.levelAnchor μ c) w.form,hβ₁⟩
  let β₂ := Form.pullback (E:=K₂S) (W₂.levelAnchor μ c) w.form
  have hF := actual_cross_window_lift_signed_form A hω (W₁.levelAnchor_smooth μ c hμ hmul) ⟨hb₂,hP₂⟩
  let J₁ := W₁.ambient_localDiff.mfderivToContinuousLinearEquiv (by simp) (1,u.val)
  let J₂ := W₂.ambient_localDiff.mfderivToContinuousLinearEquiv (by simp) (1,v.val)
  have h₁ := J₁.toLinearEquiv.finrank_eq
  have h₂ := J₂.toLinearEquiv.finrank_eq
  change Module.finrank ℝ (D×B₁)=Module.finrank ℝ ES at h₁
  change Module.finrank ℝ (D×B₂)=Module.finrank ℝ ES at h₂
  rw [Module.finrank_prod] at h₁ h₂
  have hB : Module.finrank ℝ B₁=Module.finrank ℝ B₂ := Nat.add_left_cancel (h₁.trans h₂.symm)
  have hDim : Module.finrank ℝ K₁S=Module.finrank ℝ K₂S := by
    simp only [finrank_euclideanSpace_fin,hB]
  refine ⟨A,actual_open_signed_pullback_is_localDiffeomorph A.domain A.lift A.lift_smooth β₁ β₂ hF hDim,
    hF,fun z=>⟨actual_cross_window_lift_full_stabilizer A z,?_⟩⟩
  exact ⟨(A.phase z)⁻¹*g,(actual_cross_window_lift_anchor_orbit A z).symm⟩

end Original
#print axioms actual_open_signed_pullback_is_localDiffeomorph
#print axioms exists_actual_cross_window_literal_symplectic_overlap
end CannasHarness.Smooth.Ch30ActualCrossWindow
