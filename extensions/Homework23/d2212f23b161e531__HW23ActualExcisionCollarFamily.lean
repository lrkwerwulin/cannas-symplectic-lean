import CannasHarness.HW23ActualExcisionBoundaryComponents
import CannasHarness.HW23ActualExcisionOuterCollar
import Mathlib.Topology.Constructions.SumProd

/-! The actual family of outer collars glues over the literal frontier
of the small excised surface. All spaces use their original inherited
topologies; no smooth collar, orientation or integration is inferred. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
noncomputable section
open Function Set Topology Metric
open scoped Manifold

namespace CannasHarness.Smooth.HW23ActualExcisionCollarFamily
open CannasHarness.Smooth.HW23ActualFixedPointTangent
open CannasHarness.Smooth.HW23ActualSurfacePrimitiveTangent
open CannasHarness.Smooth.HW23ActualUniformRadialJet
open CannasHarness.Smooth.HW23ActualFixedPointExcision
open CannasHarness.Smooth.HW23ActualExcisionBoundaryComponents
open CannasHarness.Smooth.HW23ActualExcisionOuterCollar

section OpenPieces

variable {ι X Y : Type*} [TopologicalSpace ι] [TopologicalSpace X] [TopologicalSpace Y]

private def openPiecesMap (U : ι → Set X) (e : ∀ i, Y ≃ₜ U i) :
    ι × Y → (⋃ i, U i : Set X) :=
  fun a => ⟨e a.1 a.2,mem_iUnion.mpr ⟨a.1,(e a.1 a.2).property⟩⟩

/-- An actual family of disjoint open pieces with uniform local models:
the glued forward map is the literal piece inclusion, and is open by
decomposing each open product subset into its open fibers. -/
private def disjointOpenPiecesHomeo [DiscreteTopology ι] (U : ι → Set X)
    (hU : ∀ i, IsOpen (U i)) (hD : Pairwise (Disjoint on U)) (e : ∀ i, Y ≃ₜ U i) :
    (ι × Y) ≃ₜ (⋃ i, U i : Set X) := by
  let f := openPiecesMap U e
  have hBij : Bijective f := by
    constructor
    · rintro ⟨i,x⟩ ⟨j,y⟩ h
      have hv : (e i x : X) = (e j y : X) := congrArg Subtype.val h
      have hij : i = j := by
        by_contra hn
        exact Set.disjoint_left.mp (hD hn) (e i x).property (hv.symm ▸ (e j y).property)
      subst j
      exact Prod.ext rfl ((e i).injective (Subtype.ext hv))
    · intro y
      obtain ⟨i,hi⟩ := mem_iUnion.mp y.property
      obtain ⟨v,hv⟩ := (e i).surjective ⟨y.val,hi⟩
      refine ⟨(i,v),Subtype.ext ?_⟩
      exact congrArg (fun x : U i => x.val) hv
  have hInc (i : ι) : IsOpenEmbedding
      (Set.inclusion (show U i ⊆ ⋃ j, U j from fun _ hx => mem_iUnion.mpr ⟨i,hx⟩)) :=
    IsOpenEmbedding.inclusion _ ((hU i).preimage continuous_subtype_val)
  have hLoc (i : ι) : Continuous (fun y : Y => f (i,y)) :=
    (hInc i).continuous.comp (e i).continuous
  have hCont : Continuous f := continuous_prod_of_discrete_left.mpr hLoc
  have hLocOpen (i : ι) : IsOpenMap (fun y : Y => f (i,y)) :=
    (hInc i).isOpenMap.comp (e i).isOpenMap
  have hOpen : IsOpenMap f := by
    intro s hs
    let V (i : ι) := (fun y : Y => (i,y)) ⁻¹' s
    have hCV (i : ι) : Continuous (fun y : Y => (i,y)) :=
      continuous_const.prodMk continuous_id
    have hIm : f '' s = ⋃ i, (fun y : Y => f (i,y)) '' V i := by
      ext x
      constructor
      · rintro ⟨⟨i,y⟩,hy,rfl⟩
        exact mem_iUnion.mpr ⟨i,y,hy,rfl⟩
      · intro hx
        obtain ⟨i,y,hy,rfl⟩ := mem_iUnion.mp hx
        exact ⟨(i,y),hy,rfl⟩
    rw [hIm]
    exact isOpen_iUnion (fun i => hLocOpen i _ (hs.preimage (hCV i)))
  exact (Equiv.ofBijective f hBij).toHomeomorphOfContinuousOpen hCont hOpen

end OpenPieces

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [AddAction RadianCircle M]
local notation "IE" => (𝓘(ℝ,E))
local notation "F" => (actualSurfaceFixedSet M)
local notation "C" p:max => (extChartAt IE p)
local notation "z" p:max => (extChartAt IE p p)
local notation "A" r:max => (actualFiniteFixedExcision (E := E) r : Set M)
local notation "B" r:max => (frontier (A r))

/-- Exact relative patch for one actual fixed point, as a subset of
the genuine excised subtype rather than a replacement surface. -/
def actualRelativeExcisionCollarPatch (r R : ℝ) (p : F) : Set (A r) :=
  {x | x.val ∈ actualFixedOpenDisk (E := E) p.val R}

/-- The collar target is the literal union *in the original excised
carrier*, inheriting its topology twice by restriction. -/
def actualExcisionCollarUnion (r R : ℝ) : Set (A r) :=
  ⋃ p : F, actualRelativeExcisionCollarPatch r R p

theorem actualRelativeExcisionCollarPatches_disjoint (r R : ℝ)
    (hD : (F).PairwiseDisjoint (fun p : M => actualFixedClosedDisk (E := E) p R)) :
    Pairwise (Disjoint on actualRelativeExcisionCollarPatch (E := E) (M := M) r R) := by
  intro p q hpq
  have hne : p.val ≠ q.val := fun h => hpq (Subtype.ext h)
  apply Set.disjoint_left.mpr
  intro x hp hq
  exact Set.disjoint_left.mp (hD p.property q.property hne)
    (actualFixedOpenDisk_subset_closedDisk p.val R hp)
    (actualFixedOpenDisk_subset_closedDisk q.val R hq)

theorem actualExcisionCollarUnion_isOpen (r R : ℝ)
    (hT : ∀ p ∈ F, closedBall (z p) R ⊆ (C p).target) :
    IsOpen (actualExcisionCollarUnion (E := E) (M := M) r R) :=
  isOpen_iUnion fun p => actualExcisionCollarPatch_relativeOpen p.val (hT p.val p.property)

private def relativePatchHomeo (r R : ℝ) (p : F) :
    actualExcisionCollarPatch (E := E) p.val r R ≃ₜ actualRelativeExcisionCollarPatch (E := E) (M := M) r R p where
  toFun x := ⟨⟨x.val,x.property.1⟩,x.property.2⟩
  invFun x := ⟨x.val.val,x.val.property,x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

variable [T2Space M]

private def localSphereClock (p : M) (e : E ≃ₗᵢ[ℝ] ℂ) {r : ℝ} (hr : 0 < r)
    (hT : closedBall (z p) r ⊆ (C p).target) :
    RadianCircle ≃ₜ actualFixedChartSphere (E := E) p r := by
  letI : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  let e' := Equiv.ofBijective (actualClockwiseSphereParam p e r hr)
    (actualClockwiseSphereParam_bijective p e r hr hT)
  have hc : Continuous e' := actualClockwiseSphereParam_continuous p e r hr hT
  exact hc.homeoOfEquivCompactToT2

private def localRelativeClockCollar (e : E ≃ₗᵢ[ℝ] ℂ) {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (hT : ∀ p ∈ F, closedBall (z p) R ⊆ (C p).target)
    (hD : (F).PairwiseDisjoint (fun p : M => actualFixedClosedDisk (E := E) p R)) (p : F) :
    (RadianCircle × Ico r R) ≃ₜ actualRelativeExcisionCollarPatch (E := E) (M := M) r R p :=
  ((localSphereClock p.val e hr (fun _ hy =>
    hT p.val p.property (mem_closedBall.mpr ((mem_closedBall.mp hy).trans hrR.le)))).prodCongr
    (Homeomorph.refl _)).trans
    ((actualExcisionOuterCollar p.val p.property hr hrR (hT p.val p.property) hD).trans
      (relativePatchHomeo r R p))

private def frontierClockPresentation (hF : (F).Finite) (e : E ≃ₗᵢ[ℝ] ℂ) {r R : ℝ}
    (hr : 0 < r) (hrR : r < R)
    (hT : ∀ p ∈ F, closedBall (z p) R ⊆ (C p).target)
    (hD : (F).PairwiseDisjoint (fun p : M => actualFixedClosedDisk (E := E) p R))
    (hB : (B r) = ⋃ p ∈ F, actualFixedChartSphere (E := E) p r) :
    (F × RadianCircle) ≃ₜ B r :=
  actualExcisionBoundaryHomeo hF e r hr
    (fun p hp _ hx => hT p hp (mem_closedBall.mpr ((mem_closedBall.mp hx).trans hrR.le)))
    (fun _ hp _ hq hn => (hD hp hq hn).mono
      (image_mono (fun _ hx => mem_closedBall.mpr ((mem_closedBall.mp hx).trans hrR.le)))
      (image_mono (fun _ hx => mem_closedBall.mpr ((mem_closedBall.mp hx).trans hrR.le))))
    hB

/-- Genuine topological collar of the entire literal excision
frontier onto the relative open union of the actual outer patches. -/
def actualExcisionGlobalCollar (hF : (F).Finite) (e : E ≃ₗᵢ[ℝ] ℂ) {r R : ℝ}
    (hr : 0 < r) (hrR : r < R)
    (hT : ∀ p ∈ F, closedBall (z p) R ⊆ (C p).target)
    (hD : (F).PairwiseDisjoint (fun p : M => actualFixedClosedDisk (E := E) p R))
    (hB : (B r) = ⋃ p ∈ F, actualFixedChartSphere (E := E) p r) :
    ((B r) × Ico r R) ≃ₜ actualExcisionCollarUnion (E := E) (M := M) r R := by
  letI : Finite F := hF.to_subtype
  exact (((frontierClockPresentation hF e hr hrR hT hD hB).symm.prodCongr
    (Homeomorph.refl _)).trans (Homeomorph.prodAssoc _ _ _)).trans
    (disjointOpenPiecesHomeo (actualRelativeExcisionCollarPatch (E := E) (M := M) r R)
      (fun p => actualExcisionCollarPatch_relativeOpen p.val (hT p.val p.property))
      (actualRelativeExcisionCollarPatches_disjoint r R hD)
      (localRelativeClockCollar e hr hrR hT hD))

theorem actualExcisionGlobalCollar_realClock (hF : (F).Finite) (e : E ≃ₗᵢ[ℝ] ℂ) {r R : ℝ}
    (hr : 0 < r) (hrR : r < R)
    (hT : ∀ p ∈ F, closedBall (z p) R ⊆ (C p).target)
    (hD : (F).PairwiseDisjoint (fun p : M => actualFixedClosedDisk (E := E) p R))
    (hB : (B r) = ⋃ p ∈ F, actualFixedChartSphere (E := E) p r)
    (p : F) (t : ℝ) (s : Ico r R) :
    (actualExcisionGlobalCollar hF e hr hrR hT hD hB
      ((frontierClockPresentation hF e hr hrR hT hD hB) (p,(t : RadianCircle)),s)).val.val =
      (C p.val).symm (ordinaryFixedPointChartCircle p.val e s.val (-t)) := by
  let B₀ := frontierClockPresentation hF e hr hrR hT hD hB
  let h := actualExcisionOuterCollar p.val p.property hr hrR (hT p.val p.property) hD
  let x := actualClockwiseSphereParam p.val e r hr (t : RadianCircle)
  let y := B₀.symm (B₀ (p,(t : RadianCircle)))
  let hy : y = (p,(t : RadianCircle)) := B₀.symm_apply_apply _
  change (localRelativeClockCollar e hr hrR hT hD y.1 (y.2,s)).val.val = _
  rw [hy]
  change (h (x,s) : M) = _
  exact actualExcisionOuterCollar_sameClock p.val p.property hr hrR (hT p.val p.property) hD e t s x
    (actualClockwiseSphereParam_mk p.val e r hr t)

/-- At the original inner radius the simultaneous collar fixes
every boundary point, not just some chosen representative. -/
theorem actualExcisionGlobalCollar_fixFrontier (hF : (F).Finite) (e : E ≃ₗᵢ[ℝ] ℂ) {r R : ℝ}
    (hr : 0 < r) (hrR : r < R)
    (hT : ∀ p ∈ F, closedBall (z p) R ⊆ (C p).target)
    (hD : (F).PairwiseDisjoint (fun p : M => actualFixedClosedDisk (E := E) p R))
    (hB : (B r) = ⋃ p ∈ F, actualFixedChartSphere (E := E) p r) (x : B r) :
    (actualExcisionGlobalCollar hF e hr hrR hT hD hB (x,⟨r,le_rfl,hrR⟩)).val.val = x.val := by
  let B₀ := frontierClockPresentation hF e hr hrR hT hD hB
  obtain ⟨⟨p,u⟩,rfl⟩ := B₀.surjective x
  obtain ⟨t,rfl⟩ := QuotientAddGroup.mk_surjective u
  exact actualExcisionGlobalCollar_realClock hF e hr hrR hT hD hB p t ⟨r,le_rfl,hrR⟩

variable [ProperSpace E]

/-- One true outer radius works for every smaller positive excision
radius; exact common disks and exact frontier are supplied by the
accepted original construction, not imposed as extra hypotheses. -/
theorem actualExcisionGlobalCollar_smallRadius (hF : (F).Finite) (e : E ≃ₗᵢ[ℝ] ℂ) :
    ∃ R > (0 : ℝ), ∀ r : ℝ, 0 < r → ∀ hrR : r < R,
      IsOpen (actualExcisionCollarUnion (E := E) (M := M) r R) ∧
      ∃ K : ((B r) × Ico r R) ≃ₜ actualExcisionCollarUnion (E := E) (M := M) r R,
        ∀ x : B r, (K (x,⟨r,le_rfl,hrR⟩)).val.val = x.val := by
  obtain ⟨S,hS,hCut⟩ := actualFiniteFixedDisks_commonRadius (E := E) hF
  obtain ⟨T,hT,hFront⟩ := actualFiniteFixedExcision_frontier (E := E) hF
  let R := min S T
  have hR : 0 < R := lt_min hS hT
  obtain ⟨hSep,hData⟩ := hCut R hR (min_le_left _ _)
  have hCharts (p : M) (hp : p ∈ F) := (hData p hp).1
  refine ⟨R,hR,?_⟩
  intro r hr hrR
  have hB := (hFront r hr (hrR.le.trans (min_le_right _ _))).2.2
  exact ⟨actualExcisionCollarUnion_isOpen r R hCharts,
    actualExcisionGlobalCollar hF e hr hrR hCharts hSep hB,
    actualExcisionGlobalCollar_fixFrontier hF e hr hrR hCharts hSep hB⟩

#print axioms actualRelativeExcisionCollarPatches_disjoint
#print axioms actualExcisionCollarUnion_isOpen
#print axioms actualExcisionGlobalCollar
#print axioms actualExcisionGlobalCollar_realClock
#print axioms actualExcisionGlobalCollar_fixFrontier
#print axioms actualExcisionGlobalCollar_smallRadius
end CannasHarness.Smooth.HW23ActualExcisionCollarFamily
