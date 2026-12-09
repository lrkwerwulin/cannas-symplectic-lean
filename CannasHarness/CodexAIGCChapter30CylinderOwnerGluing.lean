import CannasHarness.CodexAIGCChapter30PrincipalFullWindow
import CannasHarness.CodexAIGCChapter30CircleTransition

/-! Cannas da Silva §30.3, PDF 203 / printed 195, b015–017.
Disjoint actual reduced-base owner gluing on the model moment cylinder.
No identification with the ambient DH measure is claimed. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function MeasureTheory TopologicalSpace
open scoped Manifold ContDiff Topology ENNReal
namespace CannasHarness.Smooth.Ch30LocalDHDensity
open Ch30CouplingNearZero Ch17HodgeCovector Ch17IntegratedAdjoint Ch17TopFormLinearity
  Ch30ReducedVolume

section Time
variable {Z : Type*} [TopologicalSpace Z]

/-- The actual time coordinate of the native open coupling strip. -/
def cylinderTime (ε : ℝ) (q : momentOpenStrip Z ε) : ℝ := q.val.2

theorem cylinderTime_measurable (ε : ℝ) [MeasurableSpace (momentOpenStrip Z ε)]
    [BorelSpace (momentOpenStrip Z ε)] :
    Measurable (cylinderTime (Z := Z) ε) :=
  (continuous_snd.comp continuous_subtype_val).measurable

/-- The empty reduced-base case has identically zero model pushforward. -/
theorem cylinderTime_map_eq_zero_of_empty_base {B : Type*} [IsEmpty B] (π : Z → B)
    (ε : ℝ) [MeasurableSpace (momentOpenStrip Z ε)] [BorelSpace (momentOpenStrip Z ε)]
    (η : Measure (momentOpenStrip Z ε)) :
    Measure.map (cylinderTime (Z := Z) ε) η = 0 := by
  ext J hJ
  have h : cylinderTime (Z := Z) ε ⁻¹' J = ∅ := eq_empty_iff_forall_notMem.mpr
    (fun q => isEmptyElim (π q.val.1))
  simp [Measure.map_apply (cylinderTime_measurable ε) hJ, h]

end Time

section Owners
variable {m : ℕ} {Z B G : Type*}
  [TopologicalSpace Z] [ChartedSpace (LevelModel m) Z]
  [TopologicalSpace B] [ChartedSpace (ReducedModel m) B]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace ℝ G]
  {ψ : SmoothAction ℝ G (LevelModel m) Z} {π : Z → B}
local notation "FB" => ReducedModel m

/-- A chosen genuine principal trivialization and one native reduced-base
chart centered inside it. Their overlap is the base patch of this owner. -/
structure PrincipalCylinderOwner
    (ψ : SmoothAction ℝ G (LevelModel m) Z) (π : Z → B) where
  center : B
  principal : Ch30Chern.PrincipalChart (F := FB) ψ π
  mem_patch : center ∈ principal.patch

def PrincipalCylinderOwner.basePatch (c : PrincipalCylinderOwner ψ π) : Set B :=
  c.principal.patch ∩ (chartAt FB c.center).source

theorem PrincipalCylinderOwner.open_basePatch (c : PrincipalCylinderOwner ψ π) :
    IsOpen c.basePatch := c.principal.open_patch.inter (chartAt FB c.center).open_source

/-- These owners are recovered from the original principal-bundle structure,
not provided as an assumed measure-theoretic cover. -/
theorem exists_countable_principalCylinderOwners [SecondCountableTopology B] [Nonempty B]
    (h : IsPrincipalBundle (F := FB) ψ π) :
    ∃ C : ℕ → PrincipalCylinderOwner ψ π, (⋃ i, (C i).basePatch) = univ := by
  classical
  choose g hg using Ch30Chern.principalChart_cover (F := FB) h
  let c (b : B) : PrincipalCylinderOwner ψ π := ⟨b,g b,hg b⟩
  have hc : (univ : Set B) ⊆ ⋃ b, (c b).basePatch :=
    fun b _ => mem_iUnion.mpr ⟨b,hg b,mem_chart_source FB b⟩
  obtain ⟨p,hp⟩ := isLindelof_univ.indexed_countable_subcover (fun b => (c b).basePatch)
    (fun b => (c b).open_basePatch) hc
  exact ⟨fun i => c (p i),eq_univ_of_univ_subset hp⟩

/-- A rectangle in the owner's native base coordinates gives exactly the
literal saturated inverse image of its original base piece and time set. -/
theorem PrincipalCylinderOwner.full_rectangle_eq (C : PrincipalCylinderOwner ψ π)
    (ε : ℝ) (K : Set B) (hK : K ⊆ C.basePatch) (J : Set ℝ) :
    principalFiberWindow ε C.center C.principal.chart (((chartAt FB C.center) '' K) ×ˢ J) univ =
      {q | π q.val.1 ∈ K ∧ q.val.2 ∈ J} := by
  rw [principalFiberWindow_full_eq_quotient ε C.center π C.principal.patch C.principal.chart
    C.principal.source_eq C.principal.base]
  let c := chartAt FB C.center
  ext q
  constructor
  · rintro ⟨_,hq,⟨b,hb,hb'⟩,ht⟩
    have hh : b = π q.val.1 := c.injOn (hK hb).2 hq hb'
    exact ⟨hh ▸ hb,ht⟩
  · rintro ⟨hq,hj⟩
    exact ⟨(hK hq).1,(hK hq).2,⟨π q.val.1,hq,rfl⟩,hj⟩

theorem PrincipalCylinderOwner.rectangle_supported (C : PrincipalCylinderOwner ψ π)
    (ε : ℝ) (K : Set B) (hK : K ⊆ C.basePatch) (J : Set ℝ)
    (hJ : J ⊆ {t : ℝ | |t| < ε}) :
    ((chartAt FB C.center) '' K) ×ˢ J ⊆
      (((chartAt FB C.center).target ∩ (chartAt FB C.center).symm ⁻¹' C.principal.patch) ×ˢ
       {t : ℝ | |t| < ε}) := by
  let c := chartAt FB C.center
  rintro ⟨u,t⟩ ⟨⟨b,hb,rfl⟩,ht⟩
  have hc : b ∈ c.source := (hK hb).2
  refine ⟨⟨c.map_source hc,?_⟩,hJ ht⟩
  change c.symm (c b) ∈ C.principal.patch
  rw [c.left_inv hc]
  exact (hK hb).1

end Owners

section Measured
variable {m : ℕ} {X Z B G : Type*}
  [TopologicalSpace X] [ChartedSpace (AmbientModel m) X] [IsManifold 𝓘(ℝ,AmbientModel m) ∞ X]
  [TopologicalSpace Z] [ChartedSpace (LevelModel m) Z] [IsManifold 𝓘(ℝ,LevelModel m) ∞ Z]
  [TopologicalSpace B] [ChartedSpace (ReducedModel m) B] [IsManifold 𝓘(ℝ,ReducedModel m) ∞ B]
  [CompactSpace B] [Nonempty B]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace ℝ G] [LieGroup 𝓘(ℝ,ℝ) ∞ G]
  {ψ : SmoothAction ℝ G (AmbientModel m) X}
  {w : SymplecticForm (AmbientModel m) X} {moment : X → ℝ}
local notation "EL" => LevelModel m
local notation "FB" => ReducedModel m
local notation "V" => RealCoordinates (2*(m+1))
local notation "IL" => 𝓘(ℝ,EL)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IT" => 𝓘(ℝ,EL × ℝ)
local instance (priority := 10) ownerGluingCylinderCharts : ChartedSpace (EL × ℝ) (Z × ℝ) :=
  prodChartedSpace EL Z ℝ ℝ
local instance ownerGluingCylinderManifold : IsManifold IT ∞ (Z × ℝ) := by
  have h : IsManifold (ModelWithCorners.prod IL IR) ∞ (Z × ℝ) := inferInstance
  rw [modelWithCornersSelf_prod]
  exact h

set_option maxHeartbeats 1800000 in
/-- The actual time pushforward of the Liouville measure on the whole
model cylinder, evaluated on each supported Borel time window, is the
sum of normalized reduced-coordinate integrals over disjoint owners.
Only the cylinder carrier is measured; no ambient transport, positivity
comparison, or global Duistermaat–Heckman theorem is assumed or proved. -/
theorem actualCylinder_time_pushforward_disjoint_owners
    (R : Reduction (Z := Z) (B := B) (ψ := ψ) (w := w) (moment := moment) 0)
    (α : Form EL Z 1) (hα : IsNormalizedCircleConnection R.action α)
    (β : SmoothForms (E := FB) (M := B) 2)
    (hβ : Form.pullback (E := EL) R.quotient β.1 = Form.exteriorDerivative α)
    (p : PeriodOneCircleCoordinates G) (ε : ℝ) (hε : 0 < ε) :
    let U := momentOpenStrip Z ε
    let L : (EL × ℝ) ≃L[ℝ] V := (euclideanLastLinearSplit (2*m+1)).symm
    letI := linearRechart (M := U) L
    letI := linearRechart_isManifold (M := U) L
    ∀ [MeasurableSpace U] [BorelSpace U] [SecondCountableTopology U] (W : SymplecticForm V U)
      (_hW : ∀ z : U, (show AlternatingFiber V 2 from W.form z) =
        (show AlternatingFiber (EL × ℝ) 2 from couplingForm R.quotient R.reduced α z.val).compContinuousLinearMap L.symm.toContinuousLinearMap)
      (η : LiouvilleMeasure (n := m+1) W),
      ∃ C : ℕ → PrincipalCylinderOwner R.action R.quotient,
        (⋃ i, (C i).basePatch) = univ ∧
        ∀ (J : Set ℝ), MeasurableSet J → J ⊆ {t : ℝ | |t| < ε} →
          Measure.map (cylinderTime (Z := Z) ε) η.measure J =
            ∑' i, ∫⁻ u in (((chartAt FB (C i).center) '' (disjointed (fun k => (C k).basePatch) i)) ×ˢ J),
              ENNReal.ofReal |((↑m.factorial : ℝ)⁻¹) *
                Form.inChart (affineBaseTopForm R β u.2) (C i).center u.1
                  (fun j => EuclideanSpace.single j 1)| ∂volume := by
  dsimp only
  classical
  let U := momentOpenStrip Z ε
  let L : (EL × ℝ) ≃L[ℝ] V := (euclideanLastLinearSplit (2*m+1)).symm
  letI := linearRechart (M := U) L
  letI := linearRechart_isManifold (M := U) L
  letI : SecondCountableTopology B := ChartedSpace.secondCountable_of_sigmaCompact FB B
  letI : MeasurableSpace B := borel B
  letI : BorelSpace B := ⟨rfl⟩
  intro mU bU scU W hW η
  obtain ⟨C,hC⟩ := exists_countable_principalCylinderOwners R.principal
  refine ⟨C,hC,?_⟩
  intro J hJ hJ'
  let O (i : ℕ) : Set B := (C i).basePatch
  let K := disjointed O
  let A (i : ℕ) : Set (FB × ℝ) := ((chartAt FB (C i).center) '' K i) ×ˢ J
  let P (i : ℕ) : Set U := {q | R.quotient q.val.1 ∈ K i ∧ q.val.2 ∈ J}
  let f (i : ℕ) (u : FB × ℝ) : ℝ≥0∞ :=
    ENNReal.ofReal |((↑m.factorial : ℝ)⁻¹) *
      Form.inChart (affineBaseTopForm R β u.2) (C i).center u.1
        (fun j => EuclideanSpace.single j 1)|
  have hKs (i : ℕ) : K i ⊆ (C i).basePatch := disjointed_subset O i
  have hKm : ∀ i, MeasurableSet (K i) := MeasurableSet.disjointed
    (fun i => (C i).open_basePatch.measurableSet)
  have hCover : (⋃ i, K i) = univ := by
    change (⋃ i, disjointed O i) = univ
    rw [iUnion_disjointed]
    exact hC
  have hPUnion : cylinderTime (Z := Z) ε ⁻¹' J = ⋃ i, P i := by
    ext q
    constructor
    · intro hq
      have hmem : R.quotient q.val.1 ∈ ⋃ i, K i := hCover.symm ▸ mem_univ _
      obtain ⟨i,hi⟩ := mem_iUnion.mp hmem
      exact mem_iUnion.mpr ⟨i,hi,hq⟩
    · intro hq
      obtain ⟨i,hi⟩ := mem_iUnion.mp hq
      exact hi.2
  have hPDisj : Pairwise (Disjoint on P) := by
    intro i j hij
    change Disjoint (P i) (P j)
    rw [Set.disjoint_left]
    exact fun q hu hv => (Set.disjoint_left.mp (disjoint_disjointed O hij)) hu.1 hv.1
  have hMass (i : ℕ) : MeasurableSet (P i) ∧
      η.measure (P i) = ∫⁻ u in A i, f i u ∂volume := by
    let c := (C i).principal
    have hAm : MeasurableSet (A i) :=
      (chartImage_measurable (m := m) (C i).center (hKm i)
        (fun b hb => (hKs i hb).2)).prod hJ
    have hAs := (C i).rectangle_supported ε (K i) (hKs i) J hJ'
    have he := (C i).full_rectangle_eq ε (K i) (hKs i) J
    have H := actualPrincipalStrip_full_window_measure R α hα β hβ c.open_patch c.chart
      c.source_eq c.target_eq c.smooth c.smooth_inv c.base c.action (C i).center (C i).mem_patch
      p ε hε W hW η (A i) hAm hAs
    change principalFiberWindow ε (C i).center c.chart (A i) univ = P i at he
    rw [he] at H
    exact ⟨H.1,H.2.2⟩
  have ht := cylinderTime_measurable (Z := Z) ε
  rw [Measure.map_apply ht hJ,hPUnion,measure_iUnion hPDisj (fun i => (hMass i).1)]
  exact tsum_congr (fun i => (hMass i).2)

end Measured

#print axioms cylinderTime_map_eq_zero_of_empty_base
#print axioms exists_countable_principalCylinderOwners
#print axioms PrincipalCylinderOwner.full_rectangle_eq
#print axioms PrincipalCylinderOwner.rectangle_supported
#print axioms actualCylinder_time_pushforward_disjoint_owners
end CannasHarness.Smooth.Ch30LocalDHDensity
