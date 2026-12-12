import CannasHarness.Chapter28RestrictedUniformOrbitTube
import CannasHarness.Chapter28ActualQuotientSmoothDescent
import Mathlib.Geometry.Manifold.Algebra.SMul

/-! Actual normal radial scaling on the native associated quotient. The
formula is descended through the FULL actual H relation. C∞ and relative
identities are proved on genuinely radial windows, not assumed for an
arbitrary old tube. Joint time regularity is a separate next step. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualAssociatedRadialMaps
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualStabilizerTransverseSlice
open CannasHarness.Chapter28ActualNormalStabilizerAction
open CannasHarness.Chapter28ActualTopologicalAssociatedTube
open CannasHarness.Chapter28ActualAssociatedSmoothAtlas
open CannasHarness.Chapter28UniformAssociatedOrbitTube
open CannasHarness.Chapter28ActualSmoothAssociatedTube
open CannasHarness.Chapter28ActualQuotientSmoothDescent
open CannasHarness.Chapter28InvariantRadialNormalWindow
variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
local notation "I" => 𝓘(ℝ,E)
variable {ψ : SmoothAction D G E M} {p : M} {L N : Submodule ℝ E}
  {C : ActualStabilizerTransverseChart ψ p L N}
  (T : ActualTopologicalAssociatedTube ψ p C)

/-- A total extension; outside the domain of radial scaling use the zero
section. Only the valid-scaling region is later claimed smooth. -/
def radialRepresentative (t : ℝ) (z : G × normalOpen T) : TubeQuotient T := by
  classical
  exact if ht : t • z.2.val ∈ T.normalDomain then tubeProjection T (z.1,⟨t • z.2.val,ht⟩)
    else tubeProjection T (z.1,⟨0,T.normal_zero⟩)

private theorem radialRepresentative_respects (t : ℝ) (z w : G × normalOpen T)
    (hr : T.relation z w) : radialRepresentative T t z = radialRepresentative T t w := by
  classical
  letI : MulAction ↥(ψ.stabilizer p) N := normalAction ψ p C
  obtain ⟨h,hg,hw⟩ := (T.relation_exact z.1 w.1 z.2 w.2).mp hr
  have hTw : t • w.2.val = h • (t • z.2.val) := by
    rw [hw]
    exact (actual_normal_radial_commutes (C := C) h t z.2.val).symm
  by_cases ht : t • z.2.val ∈ T.normalDomain
  · have hw' : t • w.2.val ∈ T.normalDomain := by
      rw [hTw]
      exact (T.normal_invariant h _).mpr ht
    simp only [radialRepresentative,dif_pos ht,dif_pos hw']
    apply Quotient.sound
    exact (T.relation_exact _ _ _ _).mpr ⟨h,hg,hTw⟩
  · have hw' : t • w.2.val ∉ T.normalDomain := by
      rw [hTw,T.normal_invariant]
      exact ht
    simp only [radialRepresentative,dif_neg ht,dif_neg hw']
    apply Quotient.sound
    exact (T.relation_exact _ _ _ _).mpr ⟨h,hg,(normalAction_zero ψ p C h).symm⟩

/-- Literal normal scaling descended through the actual native H quotient. -/
def radialMap (t : ℝ) : TubeQuotient T → TubeQuotient T :=
  Quotient.lift (radialRepresentative T t) (radialRepresentative_respects T t)

/-- Exact formula whenever the scaled actual normal vector remains in V. -/
theorem radialMap_actual (t : ℝ) (z : G × normalOpen T) (ht : t • z.2.val ∈ T.normalDomain) :
    radialMap T t (tubeProjection T z) = tubeProjection T (z.1,⟨t • z.2.val,ht⟩) := by
  classical
  exact dif_pos ht

/-- The zero-time map is the actual zero-section orbit projection. -/
theorem radialMap_zero (g : G) (v : normalOpen T) :
    radialMap T 0 (tubeProjection T (g,v)) = tubeProjection T (g,⟨0,T.normal_zero⟩) := by
  simpa only [zero_smul] using radialMap_actual T 0 (g,v) (by simpa only [zero_smul] using T.normal_zero)

/-- At time one it is the actual identity, including the original quotient topology. -/
theorem radialMap_one (q : TubeQuotient T) : radialMap T 1 q = q := by
  induction q using Quotient.inductionOn with
  | h z =>
    change radialMap T 1 (tubeProjection T z) = tubeProjection T z
    rw [radialMap_actual T 1 z (by simpa only [one_smul] using z.2.property)]
    apply congrArg (tubeProjection T)
    apply Prod.ext
    · rfl
    apply Subtype.ext
    exact one_smul ℝ z.2.val

/-- Every zero-section point stays fixed at EVERY time. -/
theorem radialMap_fixes_orbit (t : ℝ) (g : G) :
    radialMap T t (tubeProjection T (g,⟨0,T.normal_zero⟩)) = tubeProjection T (g,⟨0,T.normal_zero⟩) := by
  simpa only [smul_zero] using radialMap_actual T t (g,⟨0,T.normal_zero⟩) (by simpa only [smul_zero] using T.normal_zero)

/-- It projects to the actual ORIGINAL orbit, not an abstract zero set. -/
theorem radialMap_zero_original (g : G) (v : normalOpen T) :
    (actualTubeHomeomorph T (radialMap T 0 (tubeProjection T (g,v)))).val = ψ.action g p := by
  rw [radialMap_zero,tubeProjection_identification]
  change ψ.action g (C.chart.symm 0) = ψ.action g p
  rw [C.inverse_center]

/-- Each valid radial time is native C∞ on the ACTUAL quotient. -/
theorem radialMap_smooth [LieGroup 𝓘(ℝ,D) ∞ G] (R : UniformOrbitProduct T)
    (t : ℝ) (hRad : ∀ v ∈ T.normalDomain, t • v ∈ T.normalDomain) :
    letI := tubeChartedSpace T
    ContMDiff I I ∞ (radialMap T t) := by
  letI := tubeChartedSpace T
  let S : G × normalOpen T → G × normalOpen T := fun z ↦ (z.1,⟨t • z.2.val,hRad z.2.val z.2.property⟩)
  have hn : ContMDiff ((𝓘(ℝ,D)).prod 𝓘(ℝ,N)) 𝓘(ℝ,N) ∞ (fun z : G × normalOpen T ↦ (S z).2) := by
    apply (ContMDiff.subtypeVal_comp_iff (normalOpen T) _).mp
    have hv : ContMDiff ((𝓘(ℝ,D)).prod 𝓘(ℝ,N)) 𝓘(ℝ,N) ∞
        (fun z : G × normalOpen T ↦ z.2.val) :=
      (contMDiff_subtype_val (U := normalOpen T)).comp contMDiff_snd
    have ht : ContMDiff ((𝓘(ℝ,D)).prod 𝓘(ℝ,N)) 𝓘(ℝ,ℝ) ∞ (fun _ : G × normalOpen T ↦ t) := contMDiff_const
    exact ht.smul hv
  have hS : ContMDiff ((𝓘(ℝ,D)).prod 𝓘(ℝ,N)) ((𝓘(ℝ,D)).prod 𝓘(ℝ,N)) ∞ S :=
    contMDiff_fst.prodMk hn
  apply (actual_quotient_smooth_descent R (radialMap T t)).mpr
  exact ((tubeProjection_smooth T).comp hS).congr (fun z ↦ radialMap_actual T t z (hRad z.2.val z.2.property))

/-- Actual G equivariance, proved on native representatives. -/
theorem radialMap_G_equivariant (t : ℝ)
    (hRad : ∀ v ∈ T.normalDomain, t • v ∈ T.normalDomain) (a : G) (q : TubeQuotient T) :
    radialMap T t (quotientAction T a q) = quotientAction T a (radialMap T t q) := by
  induction q using Quotient.inductionOn with
  | h x =>
    let z : G × normalOpen T := x
    change radialMap T t (quotientAction T a (tubeProjection T (z.1,z.2))) =
      quotientAction T a (radialMap T t (tubeProjection T (z.1,z.2)))
    rw [quotientAction_representative,
      radialMap_actual T t (a*z.1,z.2) (hRad z.2.val z.2.property),
      radialMap_actual T t (z.1,z.2) (hRad z.2.val z.2.property),quotientAction_representative]

/-- Scalar semigroup identity on the genuine valid domain, fixing the orbit. -/
theorem radialMap_mul (s t : ℝ)
    (hS : ∀ v ∈ T.normalDomain, s • v ∈ T.normalDomain)
    (hT : ∀ v ∈ T.normalDomain, t • v ∈ T.normalDomain)
    (q : TubeQuotient T) : radialMap T s (radialMap T t q) = radialMap T (s*t) q := by
  induction q using Quotient.inductionOn with
  | h x =>
    let z : G × normalOpen T := x
    change radialMap T s (radialMap T t (tubeProjection T z)) = radialMap T (s*t) (tubeProjection T z)
    have hST : (s*t) • z.2.val ∈ T.normalDomain := by
      rw [mul_smul]
      exact hS _ (hT _ z.2.property)
    rw [radialMap_actual T t z (hT _ z.2.property),
      radialMap_actual T s (z.1,⟨t • z.2.val,hT _ z.2.property⟩) (hS _ (hT _ z.2.property)),
      radialMap_actual T (s*t) z hST]
    congr 1
    apply Prod.ext
    · rfl
    apply Subtype.ext
    exact (mul_smul s t z.2.val).symm

end CannasHarness.Chapter28ActualAssociatedRadialMaps
