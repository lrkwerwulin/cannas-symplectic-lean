import CannasHarness.Chapter28ActualAssociatedRadialMaps

/-! Jointly native-smooth fiberwise radial homotopy, relative to the actual
original orbit, on a genuinely constructed invariant radial associated tube.
A continuous strong contraction is constructed, not merely a family of maps.
A relative differential-form primitive/minimal coupling remains separate. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualFiberContraction
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualStabilizerTransverseSlice
open CannasHarness.Chapter28ActualTopologicalAssociatedTube
open CannasHarness.Chapter28ActualAssociatedSmoothAtlas
open CannasHarness.Chapter28UniformAssociatedOrbitTube
open CannasHarness.Chapter28ActualQuotientLocalSections
open CannasHarness.Chapter28ActualSmoothAssociatedTube
open CannasHarness.Chapter28ActualAssociatedRadialMaps
variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
local notation "I" => 𝓘(ℝ,E)
variable {ψ : SmoothAction D G E M} {p : M} {L N : Submodule ℝ E}
  {C : ActualStabilizerTransverseChart ψ p L N}
  (T : ActualTopologicalAssociatedTube ψ p C)

/-- The genuine open validity domain of radial scaling, BEFORE quotienting. -/
def radialValidity : TopologicalSpace.Opens (ℝ × (G × normalOpen T)) :=
  ⟨{x | x.1 • x.2.2.val ∈ T.normalDomain},
    T.normal_open.preimage (continuous_fst.smul (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)))⟩

/-- Joint native C∞ on the actual open valid-scaling representative domain. -/
theorem radial_representative_joint_smoothAt (t : ℝ) (z : G × normalOpen T)
    (ht : t • z.2.val ∈ T.normalDomain) :
    letI := tubeChartedSpace T
    ContMDiffAt ((𝓘(ℝ,ℝ)).prod ((𝓘(ℝ,D)).prod 𝓘(ℝ,N))) I ∞
      (fun x : ℝ × (G × normalOpen T) ↦ radialMap T x.1 (tubeProjection T x.2)) (t,z) := by
  letI := tubeChartedSpace T
  let S : radialValidity T → G × normalOpen T := fun x ↦
    (x.val.2.1,⟨x.val.1 • x.val.2.2.val,x.property⟩)
  have htime : ContMDiff ((𝓘(ℝ,ℝ)).prod ((𝓘(ℝ,D)).prod 𝓘(ℝ,N))) 𝓘(ℝ,ℝ) ∞
      (fun x : radialValidity T ↦ x.val.1) := contMDiff_fst.comp contMDiff_subtype_val
  have hv : ContMDiff ((𝓘(ℝ,ℝ)).prod ((𝓘(ℝ,D)).prod 𝓘(ℝ,N))) 𝓘(ℝ,N) ∞
      (fun x : radialValidity T ↦ x.val.2.2.val) :=
    (contMDiff_subtype_val (U := normalOpen T)).comp
      ((contMDiff_snd.comp contMDiff_snd).comp contMDiff_subtype_val)
  have hn : ContMDiff ((𝓘(ℝ,ℝ)).prod ((𝓘(ℝ,D)).prod 𝓘(ℝ,N))) 𝓘(ℝ,N) ∞
      (fun x : radialValidity T ↦ (S x).2) :=
    (ContMDiff.subtypeVal_comp_iff (normalOpen T) _).mp (htime.smul hv)
  have hg : ContMDiff ((𝓘(ℝ,ℝ)).prod ((𝓘(ℝ,D)).prod 𝓘(ℝ,N))) 𝓘(ℝ,D) ∞
      (fun x : radialValidity T ↦ (S x).1) :=
    (contMDiff_fst.comp contMDiff_snd).comp contMDiff_subtype_val
  have hS := hg.prodMk hn
  have hAll : ContMDiff ((𝓘(ℝ,ℝ)).prod ((𝓘(ℝ,D)).prod 𝓘(ℝ,N))) I ∞
      (fun x : radialValidity T ↦ radialMap T x.val.1 (tubeProjection T x.val.2)) :=
    ((tubeProjection_smooth T).comp hS).congr (fun x ↦ radialMap_actual T x.val.1 x.val.2 x.property)
  exact (contMDiffAt_subtype_iff (U := radialValidity T) (x := ⟨(t,z),ht⟩)).mp hAll.contMDiffAt

/-- Joint native C∞ AFTER the actual quotient, proved using actual
projection-section germs. It is not inferred from separate smoothness. -/
theorem radial_joint_smoothAt_of_representative [LieGroup 𝓘(ℝ,D) ∞ G]
    (R : UniformOrbitProduct T) (t : ℝ) (z : G × normalOpen T)
    (ht : t • z.2.val ∈ T.normalDomain) :
    letI := tubeChartedSpace T
    ContMDiffAt ((𝓘(ℝ,ℝ)).prod I) I ∞
      (fun x : ℝ × TubeQuotient T ↦ radialMap T x.1 x.2) (t,tubeProjection T z) := by
  letI := tubeChartedSpace T
  obtain ⟨s,hs,hz,hr⟩ := quotientProjection_has_right_section_germ R z
  let S : ℝ × TubeQuotient T → ℝ × (G × normalOpen T) := fun x ↦ (x.1,s x.2)
  have hS : ContMDiffAt ((𝓘(ℝ,ℝ)).prod I) ((𝓘(ℝ,ℝ)).prod ((𝓘(ℝ,D)).prod 𝓘(ℝ,N))) ∞ S
      (t,tubeProjection T z) := contMDiffAt_fst.prodMk (hs.comp (t,tubeProjection T z)
        (show ContMDiffAt ((𝓘(ℝ,ℝ)).prod I) I ∞ Prod.snd (t,tubeProjection T z) from contMDiffAt_snd))
  have hSz : S (t,tubeProjection T z) = (t,z) := Prod.ext rfl hz
  have hComp := (radial_representative_joint_smoothAt T t z ht).comp_of_eq hS hSz
  have he : (fun x : ℝ × TubeQuotient T ↦ tubeProjection T (s x.2)) =ᶠ[𝓝 (t,tubeProjection T z)] Prod.snd :=
    hr.comp_tendsto continuousAt_snd
  have hEq : (fun x : ℝ × TubeQuotient T ↦ radialMap T x.1 (tubeProjection T (s x.2))) =ᶠ[𝓝 (t,tubeProjection T z)]
      (fun x : ℝ × TubeQuotient T ↦ radialMap T x.1 x.2) := he.mono (fun x hx ↦ congrArg (radialMap T x.1) hx)
  exact hComp.congr_of_eventuallyEq hEq.symm

/-- In a genuinely balanced tube, the time-and-quotient map is native C∞
at every |t|≤1, including the endpoints as an ambient native smooth germ. -/
theorem radial_joint_smoothAt [LieGroup 𝓘(ℝ,D) ∞ G]
    (R : UniformOrbitProduct T)
    (hRad : ∀ t : ℝ, |t| ≤ 1 → ∀ v ∈ T.normalDomain, t • v ∈ T.normalDomain)
    (t : ℝ) (ht : |t| ≤ 1) (q : TubeQuotient T) :
    letI := tubeChartedSpace T
    ContMDiffAt ((𝓘(ℝ,ℝ)).prod I) I ∞
      (fun x : ℝ × TubeQuotient T ↦ radialMap T x.1 x.2) (t,q) := by
  letI := tubeChartedSpace T
  induction q using Quotient.inductionOn with
  | h x =>
    let z : G × normalOpen T := x
    exact radial_joint_smoothAt_of_representative T R t z (hRad t ht z.2.val z.2.property)

/-- The actual zero-section subset, identified with the ORIGINAL G orbit
by radialMap_zero_original; no arbitrary embedded subset is substituted. -/
def zeroOrbit : Set (TubeQuotient T) :=
  range (fun g : G ↦ tubeProjection T (g,⟨0,T.normal_zero⟩))

/-- A genuine continuous strong fiber contraction, identity at 0 and
actual orbit retraction at 1, with joint native smooth germs as above. -/
def actualFiberContraction [LieGroup 𝓘(ℝ,D) ∞ G]
    (R : UniformOrbitProduct T)
    (hRad : ∀ t : ℝ, |t| ≤ 1 → ∀ v ∈ T.normalDomain, t • v ∈ T.normalDomain) :
    C((Set.Icc (0 : ℝ) 1) × TubeQuotient T,TubeQuotient T) where
  toFun x := radialMap T (1-x.1.val) x.2
  continuous_toFun := by
    letI := tubeChartedSpace T
    apply continuous_iff_continuousAt.mpr
    intro x
    have ht : |1-x.1.val| ≤ 1 := by
      rw [abs_of_nonneg (sub_nonneg.mpr x.1.property.2)]
      linarith [x.1.property.1]
    have hj : Continuous (fun y : (Set.Icc (0 : ℝ) 1) × TubeQuotient T ↦ (1-y.1.val,y.2)) :=
      (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd
    have hc : ContinuousAt (fun z : ℝ × TubeQuotient T ↦ radialMap T z.1 z.2) (1-x.1.val,x.2) :=
      (radial_joint_smoothAt T R hRad (1-x.1.val) ht x.2).continuousAt
    change ContinuousAt ((fun z : ℝ × TubeQuotient T ↦ radialMap T z.1 z.2) ∘
      (fun y : (Set.Icc (0 : ℝ) 1) × TubeQuotient T ↦ (1-y.1.val,y.2))) x
    exact hc.comp_of_eq (hj.continuousAt (x := x)) rfl

/-- The continuous contraction starts at the ACTUAL identity. -/
theorem actualFiberContraction_zero [LieGroup 𝓘(ℝ,D) ∞ G] (R : UniformOrbitProduct T)
    (hRad : ∀ t : ℝ, |t| ≤ 1 → ∀ v ∈ T.normalDomain, t • v ∈ T.normalDomain) (q : TubeQuotient T) :
    actualFiberContraction T R hRad (⟨0,by constructor <;> norm_num⟩,q) = q := by
  change radialMap T (1-0) q = q
  rw [sub_zero,radialMap_one]

/-- Its endpoint maps onto the actual zero section/original orbit. -/
theorem actualFiberContraction_one_mem [LieGroup 𝓘(ℝ,D) ∞ G] (R : UniformOrbitProduct T)
    (hRad : ∀ t : ℝ, |t| ≤ 1 → ∀ v ∈ T.normalDomain, t • v ∈ T.normalDomain) (q : TubeQuotient T) :
    actualFiberContraction T R hRad (⟨1,by constructor <;> norm_num⟩,q) ∈ zeroOrbit T := by
  change radialMap T (1-1) q ∈ zeroOrbit T
  rw [sub_self]
  induction q using Quotient.inductionOn with
  | h x =>
    let z : G × normalOpen T := x
    change radialMap T 0 (tubeProjection T (z.1,z.2)) ∈ zeroOrbit T
    rw [radialMap_zero]
    exact mem_range_self z.1

/-- The entire actual original orbit stays fixed, i.e. the contraction is strong/relative. -/
theorem actualFiberContraction_fixes_orbit [LieGroup 𝓘(ℝ,D) ∞ G] (R : UniformOrbitProduct T)
    (hRad : ∀ t : ℝ, |t| ≤ 1 → ∀ v ∈ T.normalDomain, t • v ∈ T.normalDomain)
    (t : Set.Icc (0 : ℝ) 1) (q : TubeQuotient T) (hq : q ∈ zeroOrbit T) :
    actualFiberContraction T R hRad (t,q) = q := by
  obtain ⟨g,rfl⟩ := hq
  exact radialMap_fixes_orbit T (1-t.val) g

end CannasHarness.Chapter28ActualFiberContraction
