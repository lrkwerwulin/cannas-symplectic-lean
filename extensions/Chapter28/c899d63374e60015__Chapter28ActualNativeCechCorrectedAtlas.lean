import CannasHarness.Chapter28ActualNativePhysicalCechReadout
import CannasHarness.Chapter28ActualPhysicalCechPartitionPrimitive
import CannasHarness.Chapter28ActualNativePhysicalSymplecticGauge

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 18000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function
open scoped ContDiff Manifold Topology
namespace CannasHarness.Chapter28ActualNativeCechCorrectedAtlas
open CannasHarness.Smooth
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualStockPeriodActionJet
open CannasHarness.Chapter28ActualStockPeriodExponentialJet
open CannasHarness.Chapter28ActualNativeSaturatedComparisonAlgebra
open CannasHarness.Chapter28ActualNativeComparisonAtlas
open CannasHarness.Chapter28ActualNativeOriginalAffineSignedChart
open CannasHarness.Chapter28ActualPhysicalGaugeAngleEquiv
open CannasHarness.Chapter28ActualPhysicalGaugeWithinGradient
open CannasHarness.Chapter28ActualPhysicalPotentialPeriodCalibration
open CannasHarness.Chapter28ActualNativePhysicalGaugeDiffeomorph
open CannasHarness.Chapter28ActualNativePhysicalSymplecticGauge
open CannasHarness.Chapter28ActualPhysicalCechTripleIntegralDefect
open CannasHarness.Chapter28ActualPhysicalCechApexContraction
open CannasHarness.Chapter28ActualNativePhysicalCechReadout
open CannasHarness.Chapter28ActualPhysicalCechPartitionPrimitive
open CannasHarness.Chapter28ActualFinitePhysicalPartition
open CannasHarness.Chapter28ActualConvexPhysicalCutTopology

variable {ι N E F M P : Type} [Fintype ι] [Fintype N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace P] [ChartedSpace F P] [IsManifold 𝓘(ℝ,F) ∞ P]
local notation "D" => CircleProductModel N
local notation "G" => (N → Circle)
local notation "V" => (D →L[ℝ] ℝ)
local notation "T" => PartialDiffeomorph 𝓘(ℝ,F) 𝓘(ℝ,F) P P ∞
local instance ambientAtlas : ChartedSpace D G := standardCircleProductChartedSpace N
local instance ambientManifold : IsManifold 𝓘(ℝ,D) ∞ G := standardCircleProductIsManifold N

/-- The actual finite family after local gauges. Its maps agree on
the entire genuine pair, not just on the interior geometric model. -/
structure ActualNativeCechCorrectedAtlas
    (φ : SmoothAction D G F P) (ζ : SymplecticForm F P) (ν : P → V)
    {a : G → M → M} {μ : M → V} {Ω : Form E M 2}
    (S : ActualNativeComparisonAtlas ι a φ.action μ ν Ω ζ.form) where
  gauge : ι → T
  gauge_checked : ∀ i, ActualNativeSaturatedComparison φ.action φ.action ν ν ζ.form ζ.form (S.windows i) (gauge i)
  atlas : ActualNativeComparisonAtlas ι a φ.action μ ν Ω ζ.form
  window_eq : ∀ i, atlas.windows i = S.windows i
  pastes : ∀ i j, EqOn (atlas.arrows i) (atlas.arrows j) ((atlas.arrows i).source ∩ (atlas.arrows j).source)
  corrected : ∀ i, atlas.arrows i = (S.arrows i).trans (gauge i).symm

/-- Exact real scalar coboundaries construct actual original
gauges. Their phase differences match the original pair arrows,
so the corrected original local comparisons agree as smooth maps. -/
theorem exists_actualNativeCechCorrectedAtlas
    (φ : SmoothAction D G F P) (ζ : SymplecticForm F P) (ν : P → V)
    (hφ : φ.IsSymplectic ζ) (hν : IsMomentMap φ ζ ν)
    (hP : Convex ℝ (range ν)) (hi : (interior (range ν)).Nonempty)
    {a : G → M → M} {μ : M → V} {Ω : Form E M 2}
    (S : ActualNativeComparisonAtlas ι a φ.action μ ν Ω ζ.form)
    (hCv : ∀ i, Convex ℝ (S.windows i)) (hReach : ∀ i, (range ν ∩ S.windows i).Nonempty)
    (F : ActualNativePhysicalCechReadout φ ζ ν S)
    (R : ActualAdditivePhysicalCech (range ν) S.windows)
    (hPhase : ∀ i j, EqOn
      (actualPhysicalPotentialPhase (actualPair (range ν) S.windows i j) (R.scalar i j) 1)
      (actualPhysicalPotentialPhase (actualPair (range ν) S.windows i j) (F.scalar i j) 1)
      (actualPair (range ν) S.windows i j))
    (B : ActualFinitePhysicalBumpPartition (range ν) S.windows) :
    Nonempty (ActualNativeCechCorrectedAtlas φ ζ ν S) := by
  classical
  let p := actualCechPartitionScalar B R
  let Q (i : ι) := range ν ∩ S.windows i
  let Z (i : ι) := ν ⁻¹' S.windows i
  have ho (i : ι) : IsOpen (S.windows i) := (S.checked i).window_open
  have hInv := actualOriginalMoment_invariant_of_abelian φ ζ ν hν
  have hQ (i : ι) : (interior (Q i)).Nonempty := by
    have hh := (hReach i).mono (actualConvexInteriorCut_approaches hP hi (ho i))
    change (interior (range ν ∩ S.windows i)).Nonempty
    rw [interior_inter,(ho i).interior_eq]
    exact closure_nonempty_iff.mp hh
  have ex (i : ι) : ∃ g : T, ActualNativePhysicalSymplecticGauge φ ζ ν (Q i) (p i) 1 (Z i) g :=
    exists_actualNativePhysicalSymplecticGauge φ ζ ν hφ hν (Q i) (hP.inter (hCv i)) (hQ i) (p i)
      (actualCechPartitionScalar_smooth ho B R i) 1 (Z i) ((ho i).preimage hν.smooth.continuous)
      (fun g x hx ↦ show ν (φ.action g x) ∈ S.windows i from (hInv g x).symm ▸ hx)
      (fun x hx ↦ ⟨mem_range_self x,hx⟩)
  choose g hg using ex
  have hc (i : ι) : ActualNativeSaturatedComparison φ.action φ.action ν ν ζ.form ζ.form (S.windows i) (g i) :=
    ⟨ho i,(hg i).source_eq,(hg i).target_eq,fun h x hx ↦
      ⟨(hg i).source_eq.symm ▸ ((hg i).equivariant h x ((hg i).source_eq ▸ hx)).1,
       ((hg i).equivariant h x ((hg i).source_eq ▸ hx)).2⟩,
      fun h x hx ↦ (hg i).target_eq.symm ▸ ((hg i).equivariant h x ((hg i).target_eq ▸ hx)).1,
      fun x hx ↦ (hg i).moment x ((hg i).source_eq ▸ hx),
      fun x hx ↦ (hg i).symplectic x ((hg i).source_eq ▸ hx)⟩
  let e' (i : ι) := (S.arrows i).trans (g i).symm
  have hcheck (i : ι) : ActualNativeSaturatedComparison a φ.action μ ν Ω ζ.form (S.windows i) (e' i) := by
    simpa only [inter_self,e'] using (S.checked i).actualTrans (hc i).actualSymm
  let A : ActualNativeComparisonAtlas ι a φ.action μ ν Ω ζ.form := ⟨S.windows,e',hcheck⟩
  refine ⟨⟨g,hc,A,fun _ ↦ rfl,?_,fun _ ↦ rfl⟩⟩
  intro i j x hx
  change x ∈ (e' i).source ∩ (e' j).source at hx
  have hxi := (hcheck i).source_iff x |>.mp hx.1
  have hxj := (hcheck j).source_iff x |>.mp hx.2
  have hxi₀ := ((S.checked i).source_iff x).mpr hxi
  have hxj₀ := ((S.checked j).source_iff x).mpr hxj
  let y := e' i x
  have hy : ν y = μ x := (hcheck i).physical_moment x hx.1
  have hyi : y ∈ (g i).source := (hc i).source_iff y |>.mpr (hy.symm ▸ hxi)
  have hyj : y ∈ (g j).source := (hc j).source_iff y |>.mpr (hy.symm ▸ hxj)
  have hgi : g i y = S.arrows i x := by
    apply (g i).right_inv
    exact (hc i).target_iff _ |>.mpr (((S.checked i).physical_moment x hxi₀).symm ▸ hxi)
  have hxy : ν (g i y) = ν y := (hc i).physical_moment y hyi
  have hV : ν y ∈ actualPair (range ν) S.windows i j := ⟨mem_range_self y,hy.symm ▸ hxi,hy.symm ▸ hxj⟩
  let u := actualPhysicalGaugeAngle (Q i) (p i) (ν y)
  let v := actualPhysicalGaugeAngle (Q j) (p j) (ν y)
  let w := actualPhysicalGaugeAngle (actualPair (range ν) S.windows i j) (R.scalar i j) (ν y)
  have hAng : v-u=w := by
    have hDif := actualCechPartitionScalar_differential hP hi ho B R i j hV
    change (actualOriginalPhysicalAngleEquiv (N:=N)).symm (fderivWithin ℝ (p j) (Q j) (ν y)) -
      (actualOriginalPhysicalAngleEquiv (N:=N)).symm (fderivWithin ℝ (p i) (Q i) (ν y)) = w
    change fderivWithin ℝ (p j) (Q j) (ν y) - fderivWithin ℝ (p i) (Q i) (ν y) =
      fderivWithin ℝ (R.scalar i j) (actualPair (range ν) S.windows i j) (ν y) at hDif
    rw [←_root_.map_sub,hDif]
    rfl
  have hExp : actualStockPeriodExp v = actualStockPeriodExp w * actualStockPeriodExp u := by
    rw [←actualStockPeriodExp_add,←hAng,sub_add_cancel]
  have hP' := hPhase i j hV
  change (1:G) * actualStockPeriodExp w = actualPhysicalPotentialPhase (actualPair (range ν) S.windows i j)
    (F.scalar i j) 1 (ν y) at hP'
  have h₀ := congrFun (hg i).forward y
  have h₁ := congrFun (hg j).forward y
  change g i y = φ.action ((1:G)*actualStockPeriodExp u) y at h₀
  change g j y = φ.action ((1:G)*actualStockPeriodExp v) y at h₁
  have hWin : ν (g i y) ∈ S.windows i ∩ S.windows j := hxy.symm ▸ hV.2
  have hT := F.reads i j (show g i y ∈ ν ⁻¹' (S.windows i ∩ S.windows j) from hWin)
  change φ.action (actualPhysicalPotentialPhase (actualPair (range ν) S.windows i j)
    (F.scalar i j) 1 (ν (g i y))) (g i y) = S.transition i j (g i y) at hT
  have hT' : φ.action (actualStockPeriodExp w * actualStockPeriodExp u) y =
      S.transition i j (g i y) := by
    calc
      _ = φ.action ((1:G) * actualStockPeriodExp w) (g i y) := by rw [h₀,one_mul,one_mul,φ.mul]
      _ = _ := by rw [hxy,←hP'] at hT; exact hT
  rw [one_mul,hExp] at h₁
  have hEnd : g j y = S.arrows j x := h₁.trans (hT'.trans
    ((congrArg (S.transition i j) hgi).trans (S.transition_at_shared_source i j x hxi₀ hxj₀).2))
  change y = (g j).symm (S.arrows j x)
  exact ((g j).left_inv hyj).symm.trans (congrArg (g j).symm hEnd)

#print axioms exists_actualNativeCechCorrectedAtlas
end CannasHarness.Chapter28ActualNativeCechCorrectedAtlas
