import CannasHarness.HW23ActualFixedPointExcision
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Connected.TotallyDisconnected

/-! The original small excision frontier is, in its inherited topology,
the finite family of entire actual clockwise radian circles.  This
does not identify a manifold integral or prove a Stokes theorem. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
noncomputable section
open Function Set Topology Metric
open scoped Manifold ContDiff

namespace CannasHarness.Smooth.HW23ActualExcisionBoundaryComponents

open CannasHarness.Smooth.HW23ActualFixedPointTangent
open CannasHarness.Smooth.HW23ActualSurfacePrimitiveTangent
open CannasHarness.Smooth.HW23ActualUniformRadialJet
open CannasHarness.Smooth.HW23ActualFixedPointExcision

/-- Exact return fibers of the genuine clockwise radian clock. -/
theorem actualClockwiseUnitClock_eq_iff (s t : ℝ) :
    ordinaryUnitClock (-s) = ordinaryUnitClock (-t) ↔ (s : RadianCircle) = t := by
  rw [ordinaryUnitClock,ordinaryUnitClock,Complex.exp_eq_exp_iff_exists_int,
    QuotientAddGroup.eq_iff_sub_mem,AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨n,hn⟩
    have hi := congrArg Complex.im hn
    simp [Complex.mul_im] at hi
    refine ⟨-n,?_⟩
    rw [zsmul_eq_mul]
    push_cast
    linarith
  · rintro ⟨n,hn⟩
    rw [zsmul_eq_mul] at hn
    have hr : -s = -t + (-(n : ℝ)) * (2 * Real.pi) := by linarith
    refine ⟨-n,?_⟩
    rw [hr]
    push_cast
    ring

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
local notation "IE" => (𝓘(ℝ,E))
local notation "C" p => (extChartAt IE p)
local notation "z" p => (extChartAt IE p p)

private theorem clockwisePoint_mem_sphere (p : M) (e : E ≃ₗᵢ[ℝ] ℂ)
    (r : ℝ) (hr : 0 < r) (t : ℝ) :
    ordinaryFixedPointChartCircle p e r (-t) ∈ sphere (z p) r := by
  rw [mem_sphere,ordinaryFixedPointChartCircle,dist_eq_norm,add_sub_cancel_left,
    norm_smul,Real.norm_eq_abs,abs_of_pos hr,e.symm.norm_map,ordinaryUnitClock_norm,mul_one]

private def actualClockwiseSphereReal (p : M) (e : E ≃ₗᵢ[ℝ] ℂ) (r : ℝ) (hr : 0 < r)
    (t : ℝ) : actualFixedChartSphere (E := E) p r :=
  ⟨(C p).symm (ordinaryFixedPointChartCircle p e r (-t)),
    ⟨ordinaryFixedPointChartCircle p e r (-t),clockwisePoint_mem_sphere p e r hr t,rfl⟩⟩

/-- The actual inverse chart sphere parameter, descended through
the clock relation just proved, not via the possibly shorter action orbit. -/
def actualClockwiseSphereParam (p : M) (e : E ≃ₗᵢ[ℝ] ℂ) (r : ℝ) (hr : 0 < r) :
    RadianCircle → actualFixedChartSphere (E := E) p r :=
  Quotient.lift (actualClockwiseSphereReal p e r hr) (fun s t h => by
    have he := (actualClockwiseUnitClock_eq_iff s t).mpr (Quotient.sound h)
    apply Subtype.ext
    simp only [actualClockwiseSphereReal,ordinaryFixedPointChartCircle,he])

@[simp] theorem actualClockwiseSphereParam_mk (p : M) (e : E ≃ₗᵢ[ℝ] ℂ)
    (r : ℝ) (hr : 0 < r) (t : ℝ) :
    (actualClockwiseSphereParam p e r hr (t : RadianCircle) : M) =
      (C p).symm (ordinaryFixedPointChartCircle p e r (-t)) := rfl

theorem actualClockwiseSphereParam_bijective (p : M) (e : E ≃ₗᵢ[ℝ] ℂ)
    (r : ℝ) (hr : 0 < r) (hT : closedBall (z p) r ⊆ (C p).target) :
    Bijective (actualClockwiseSphereParam p e r hr) := by
  constructor
  · intro a b hab
    obtain ⟨s,rfl⟩ := QuotientAddGroup.mk_surjective a
    obtain ⟨t,rfl⟩ := QuotientAddGroup.mk_surjective b
    have hst := (C p).symm.injOn (hT (sphere_subset_closedBall
      (clockwisePoint_mem_sphere p e r hr s))) (hT (sphere_subset_closedBall
      (clockwisePoint_mem_sphere p e r hr t))) (congrArg Subtype.val hab)
    rw [ordinaryFixedPointChartCircle,ordinaryFixedPointChartCircle] at hst
    apply (actualClockwiseUnitClock_eq_iff s t).mp
    apply e.symm.injective
    exact (smul_right_injective E hr.ne') (add_left_cancel hst)
  · intro x
    have h := (congrArg (fun S : Set M => x.val ∈ S)
      (actualFixedChartSphere_eq_clockwiseRange p e r hr)).mp x.property
    obtain ⟨t,ht⟩ := h
    exact ⟨(t : RadianCircle),Subtype.ext ht⟩

theorem actualClockwiseSphereParam_continuous (p : M) (e : E ≃ₗᵢ[ℝ] ℂ)
    (r : ℝ) (hr : 0 < r) (hT : closedBall (z p) r ⊆ (C p).target) :
    Continuous (actualClockwiseSphereParam p e r hr) := by
  have hclock : Continuous (fun t : ℝ => ordinaryUnitClock (-t)) := by
    unfold ordinaryUnitClock
    exact Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp continuous_neg))
  have hP : Continuous (fun t : ℝ => ordinaryFixedPointChartCircle p e r (-t)) :=
    continuous_const.add ((e.symm.continuous.comp hclock).const_smul r)
  have hY : Continuous (fun t : ℝ => (C p).symm (ordinaryFixedPointChartCircle p e r (-t))) :=
    (continuousOn_extChartAt_symm p).comp_continuous hP
      (fun t => hT (sphere_subset_closedBall (clockwisePoint_mem_sphere p e r hr t)))
  exact (hY.subtype_mk _ : Continuous (actualClockwiseSphereReal p e r hr)).quotient_lift _

variable [T2Space M] [AddAction RadianCircle M]
local notation "F" => (actualSurfaceFixedSet M)
local notation "B" r:max => (frontier (actualFiniteFixedExcision (E := E) r : Set M))

omit [T2Space M] [AddAction RadianCircle M] in
private theorem chartSphere_subset_closedDisk (p : M) (r : ℝ) :
    actualFixedChartSphere (E := E) p r ⊆ actualFixedClosedDisk (E := E) p r :=
  image_mono sphere_subset_closedBall

/-- The actual frontier map from the product of the finite fixed-point
index and the common full 2π clock.  Each value lands on its own true sphere. -/
def actualExcisionBoundaryParam (e : E ≃ₗᵢ[ℝ] ℂ) (r : ℝ) (hr : 0 < r)
    (hFront : (B r) = ⋃ p ∈ F, actualFixedChartSphere (E := E) p r) :
    F × RadianCircle → B r :=
  fun a => ⟨actualClockwiseSphereParam a.1.val e r hr a.2,by
    rw [hFront]
    exact mem_iUnion₂.mpr ⟨a.1.val,a.1.property,(actualClockwiseSphereParam a.1.val e r hr a.2).property⟩⟩

/-- No extra boundary circles and no overcount: positive simultaneous
radius yields exactly one full radian circle for every actual fixed point. -/
def actualExcisionBoundaryHomeo (hF : (F).Finite) (e : E ≃ₗᵢ[ℝ] ℂ)
    (r : ℝ) (hr : 0 < r)
    (hT : ∀ p ∈ F, closedBall (z p) r ⊆ (C p).target)
    (hSep : (F).PairwiseDisjoint (fun p : M => actualFixedClosedDisk (E := E) p r))
    (hFront : (B r) = ⋃ p ∈ F, actualFixedChartSphere (E := E) p r) :
    (F × RadianCircle) ≃ₜ B r := by
  letI : Finite F := hF.to_subtype
  letI : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  have hS (p : F) := actualClockwiseSphereParam_bijective p.val e r hr (hT p.val p.property)
  let f := actualExcisionBoundaryParam e r hr hFront
  have hf : Bijective f := by
    constructor
    · rintro ⟨p,t⟩ ⟨q,u⟩ h
      have hv : (actualClockwiseSphereParam p.val e r hr t : M) =
          (actualClockwiseSphereParam q.val e r hr u : M) := congrArg Subtype.val h
      have hpq : p = q := by
        apply Subtype.ext
        by_contra hne
        exact Set.disjoint_left.mp (hSep p.property q.property hne)
          (chartSphere_subset_closedDisk p.val r (actualClockwiseSphereParam p.val e r hr t).property)
          (hv.symm ▸ chartSphere_subset_closedDisk q.val r (actualClockwiseSphereParam q.val e r hr u).property)
      subst q
      exact Prod.ext rfl ((hS p).injective (Subtype.ext hv))
    · intro x
      have hx := (congrArg (fun S : Set M => x.val ∈ S) hFront).mp x.property
      obtain ⟨p,hp,hs⟩ := mem_iUnion₂.mp hx
      obtain ⟨t,ht⟩ := (hS (⟨p,hp⟩ : F)).surjective ⟨x.val,hs⟩
      refine ⟨(⟨p,hp⟩,t),Subtype.ext ?_⟩
      exact congrArg (fun y : actualFixedChartSphere (E := E) p r => (y : M)) ht
  let E₀ := Equiv.ofBijective f hf
  have hCont : Continuous E₀ := continuous_prod_of_discrete_left.mpr (fun p =>
    (continuous_subtype_val.comp
      (actualClockwiseSphereParam_continuous p.val e r hr (hT p.val p.property))).subtype_mk _)
  exact hCont.homeoOfEquivCompactToT2

@[simp] theorem actualExcisionBoundaryHomeo_mk (hF : (F).Finite) (e : E ≃ₗᵢ[ℝ] ℂ)
    (r : ℝ) (hr : 0 < r)
    (hT : ∀ p ∈ F, closedBall (z p) r ⊆ (C p).target)
    (hSep : (F).PairwiseDisjoint (fun p : M => actualFixedClosedDisk (E := E) p r))
    (hFront : (B r) = ⋃ p ∈ F, actualFixedChartSphere (E := E) p r) (p : F) (t : ℝ) :
    (actualExcisionBoundaryHomeo hF e r hr hT hSep hFront (p,(t : RadianCircle)) : M) =
      (C p.val).symm (ordinaryFixedPointChartCircle p.val e r (-t)) := rfl

/-- On the literal frontier, the connected component through any clock
point is the entire image of that one fixed-point circle. -/
theorem actualExcisionBoundaryHomeo_component (hF : (F).Finite) (e : E ≃ₗᵢ[ℝ] ℂ)
    (r : ℝ) (hr : 0 < r)
    (hT : ∀ p ∈ F, closedBall (z p) r ⊆ (C p).target)
    (hSep : (F).PairwiseDisjoint (fun p : M => actualFixedClosedDisk (E := E) p r))
    (hFront : (B r) = ⋃ p ∈ F, actualFixedChartSphere (E := E) p r)
    (p : F) (t : RadianCircle) :
    let H := actualExcisionBoundaryHomeo hF e r hr hT hSep hFront
    connectedComponent (H (p,t)) = range (fun u : RadianCircle => H (p,u)) := by
  letI : Finite F := hF.to_subtype
  let H := actualExcisionBoundaryHomeo hF e r hr hT hSep hFront
  let label := Prod.fst ∘ H.symm
  have hLabel : Continuous label := continuous_fst.comp H.symm.continuous
  have hCircle : Continuous (fun u : RadianCircle => H (p,u)) :=
    H.continuous.comp (continuous_const.prodMk continuous_id)
  change connectedComponent (H (p,t)) = range (fun u : RadianCircle => H (p,u))
  refine le_antisymm ?_ ((isConnected_range hCircle).subset_connectedComponent (mem_range_self t))
  intro x hx
  have h := isPreconnected_connectedComponent.constant hLabel.continuousOn hx mem_connectedComponent
  have hp : (H.symm x).1 = p := by simpa [label] using h
  refine ⟨(H.symm x).2,?_⟩
  change H (p,(H.symm x).2) = x
  have ht : (p,(H.symm x).2) = H.symm x := Prod.ext hp.symm rfl
  exact (congrArg (fun a : F × RadianCircle => H a) ht).trans (H.apply_symm_apply x)

variable [ProperSpace E]

/-- The actual simultaneous small-radius regime required by the book:
no charts, pairwise separation, or frontier formula are supplied externally. -/
theorem actualExcisionBoundaryHomeo_smallRadius (hF : (F).Finite) (e : E ≃ₗᵢ[ℝ] ℂ) :
    ∃ R > (0 : ℝ), ∀ r : ℝ, 0 < r → r ≤ R →
      ∃ H : (F × RadianCircle) ≃ₜ B r, ∀ (p : F) (t : ℝ),
        (H (p,(t : RadianCircle)) : M) =
          (C p.val).symm (ordinaryFixedPointChartCircle p.val e r (-t)) := by
  obtain ⟨R,hR,hD⟩ := actualFiniteFixedDisks_commonRadius (E := E) hF
  obtain ⟨S,hS,hFr⟩ := actualFiniteFixedExcision_frontier (E := E) hF
  refine ⟨min R S,lt_min hR hS,?_⟩
  intro r hr h
  obtain ⟨hSep,hData⟩ := hD r hr (h.trans (min_le_left R S))
  have hFront := (hFr r hr (h.trans (min_le_right R S))).2.2
  have hT (p : M) (hp : p ∈ F) := (hData p hp).1
  exact ⟨actualExcisionBoundaryHomeo hF e r hr hT hSep hFront,
    actualExcisionBoundaryHomeo_mk hF e r hr hT hSep hFront⟩

#print axioms actualClockwiseUnitClock_eq_iff
#print axioms actualClockwiseSphereParam_mk
#print axioms actualClockwiseSphereParam_bijective
#print axioms actualClockwiseSphereParam_continuous
#print axioms actualExcisionBoundaryHomeo_mk
#print axioms actualExcisionBoundaryHomeo_component
#print axioms actualExcisionBoundaryHomeo_smallRadius
end CannasHarness.Smooth.HW23ActualExcisionBoundaryComponents
