import CannasHarness.Chapter23ActualCircleStabilizerDichotomy
import Mathlib.Geometry.Manifold.Diffeomorph

/-! Cannas §23.2 p.151 b010, fixed circle branch: the literal original
singleton orbit has a zero-dimensional induced chart in the ambient manifold,
and the literal full-stabilizer coset quotient is diffeomorphic to it. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
noncomputable section
open Set Function
open scoped ContDiff Manifold Topology

namespace CannasHarness.Smooth.Chapter23CircleOrbitPeriod

local notation "Z₀" => (Fin 0 → ℝ)
local notation "I₀" => 𝓘(ℝ,Z₀)

variable {M : Type*} [TopologicalSpace M] (P : ℝ) [AddAction (AddCircle P) M]

private def singletonZeroHomeo {Y : Type*} [TopologicalSpace Y] (y₀ : Y)
    (hy : ∀ y : Y, y = y₀) : Y ≃ₜ Z₀ where
  toFun := fun _ => 0
  invFun := fun _ => y₀
  left_inv := fun y => (hy y).symm
  right_inv := fun _ => funext (fun i => Fin.elim0 i)
  continuous_toFun := continuous_const
  continuous_invFun := continuous_const

private def fixedOrbitPoint (x : M) : AddAction.orbit (AddCircle P) x :=
  ⟨x,AddAction.mem_orbit_self x⟩

omit [TopologicalSpace M] in
private theorem fixedOrbit_eq_point (x : M) (h : pointStabilizer P x = ⊤)
    (y : AddAction.orbit (AddCircle P) x) : y = fixedOrbitPoint P x := by
  apply Subtype.ext
  let z : M := y
  have hy : z ∈ AddAction.orbit (AddCircle P) x := y.property
  have hS := (actual_circle_stabilizer_top_iff_orbit_singleton P x).mp h
  have hz : z ∈ ({x} : Set M) := Eq.mp (congrArg (fun A : Set M => z ∈ A) hS) hy
  exact Set.mem_singleton_iff.mp hz

omit [TopologicalSpace M] in
private theorem fixedOrbitCoset_eq_zero (x : M) (h : pointStabilizer P x = ⊤)
    (q : AddCircle P ⧸ pointStabilizer P x) : q = 0 := by
  obtain ⟨g,rfl⟩ := QuotientAddGroup.mk_surjective q
  exact (QuotientAddGroup.eq_zero_iff g).mpr (by rw [h]; trivial)

/-- The actual orbit subtype modeled on `Fin 0 → ℝ`, with its actual
subspace topology and the chart taking its actual point to zero. -/
@[reducible]
def actualFixedCircleOrbitZeroChartedSpace (x : M) (h : pointStabilizer P x = ⊤) :
    ChartedSpace Z₀ (AddAction.orbit (AddCircle P) x) :=
  (singletonZeroHomeo (fixedOrbitPoint P x) (fixedOrbit_eq_point P x h)).toOpenPartialHomeomorph
    |>.singletonChartedSpace rfl

/-- The corresponding one-point chart on the literal stabilizer quotient. -/
@[reducible]
def actualFixedCircleCosetZeroChartedSpace (x : M) (h : pointStabilizer P x = ⊤) :
    ChartedSpace Z₀ (AddCircle P ⧸ pointStabilizer P x) :=
  (singletonZeroHomeo 0 (fixedOrbitCoset_eq_zero P x h)).toOpenPartialHomeomorph
    |>.singletonChartedSpace rfl

theorem actualFixedCircleOrbit_zero_isManifold (x : M) (h : pointStabilizer P x = ⊤) :
    letI := actualFixedCircleOrbitZeroChartedSpace P x h
    IsManifold I₀ ∞ (AddAction.orbit (AddCircle P) x) :=
  (singletonZeroHomeo (fixedOrbitPoint P x) (fixedOrbit_eq_point P x h)).toOpenPartialHomeomorph
    |>.isManifold_singleton rfl

omit [TopologicalSpace M] in
theorem actualFixedCircleCoset_zero_isManifold (x : M) (h : pointStabilizer P x = ⊤) :
    letI := actualFixedCircleCosetZeroChartedSpace P x h
    IsManifold I₀ ∞ (AddCircle P ⧸ pointStabilizer P x) :=
  (singletonZeroHomeo 0 (fixedOrbitCoset_eq_zero P x h)).toOpenPartialHomeomorph
    |>.isManifold_singleton rfl

/-- The native diffeomorphism of the literal full-stabilizer quotient to
the actual fixed orbit, in their genuine zero-dimensional charts. -/
def actualFixedCircleCosetOrbitDiffeomorph (x : M) (h : pointStabilizer P x = ⊤) :
    letI := actualFixedCircleOrbitZeroChartedSpace P x h
    letI := actualFixedCircleCosetZeroChartedSpace P x h
    (AddCircle P ⧸ pointStabilizer P x) ≃ₘ⟮I₀,I₀⟯ AddAction.orbit (AddCircle P) x := by
  letI := actualFixedCircleOrbitZeroChartedSpace P x h
  letI := actualFixedCircleCosetZeroChartedSpace P x h
  exact {
    toEquiv := {
      toFun := fun _ => fixedOrbitPoint P x
      invFun := fun _ => 0
      left_inv := fun q => (fixedOrbitCoset_eq_zero P x h q).symm
      right_inv := fun q => (fixedOrbit_eq_point P x h q).symm
    }
    contMDiff_toFun := contMDiff_const
    contMDiff_invFun := contMDiff_const
  }

theorem actualFixedCircleCosetOrbitDiffeomorph_apply_mk (x : M)
    (h : pointStabilizer P x = ⊤) (g : AddCircle P) :
    letI := actualFixedCircleOrbitZeroChartedSpace P x h
    letI := actualFixedCircleCosetZeroChartedSpace P x h
    (actualFixedCircleCosetOrbitDiffeomorph P x h (g : AddCircle P ⧸ pointStabilizer P x) : M)
      = g +ᵥ x := by
  have hg : g ∈ pointStabilizer P x := by rw [h]; trivial
  exact (show g +ᵥ x = x from hg).symm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E M]
local notation "IM" => 𝓘(ℝ,E)

/-- The actual preferred ambient chart translated so the fixed point lies
at the zero vector. No new topology or ambient differentiable model. -/
def actualFixedCircleAmbientChart (x : M) : OpenPartialHomeomorph M E :=
  (chartAt E x).transHomeomorph (Homeomorph.subRight (chartAt E x x))

theorem actualFixedCircleAmbientChart_spec (x : M) (h : pointStabilizer P x = ⊤) :
    let e := chartAt E x
    let Q := actualFixedCircleAmbientChart (E:=E) x
    x ∈ Q.source ∧ Q x = 0 ∧
    Q '' (Q.source ∩ AddAction.orbit (AddCircle P) x) = {0} ∧
    ContDiffOn ℝ ∞ (Q ∘ e.symm) e.target ∧ ContDiffOn ℝ ∞ (e ∘ Q.symm) Q.target := by
  let e := chartAt E x
  let Q := actualFixedCircleAmbientChart (E:=E) x
  have hx : x ∈ Q.source := mem_chart_source E x
  have hQ (y : M) : Q y = e y - e x := rfl
  have hQx : Q x = 0 := by rw [hQ,sub_self]
  have hEq : Q '' (Q.source ∩ AddAction.orbit (AddCircle P) x) = {0} := by
    rw [(actual_circle_stabilizer_top_iff_orbit_singleton P x).mp h]
    have hi : Q.source ∩ ({x} : Set M) = {x} := by
      refine subset_antisymm inter_subset_right ?_
      intro y hy
      rw [Set.mem_singleton_iff] at hy
      subst y
      exact ⟨hx,Set.mem_singleton x⟩
    rw [hi, Set.image_singleton,hQx]
  have hFor : ContDiffOn ℝ ∞ (Q ∘ e.symm) e.target := by
    have hc : ContDiff ℝ ∞ (fun y : E => y - e x) := contDiff_id.sub contDiff_const
    refine hc.contDiffOn.congr ?_
    intro y hy
    change Q (e.symm y) = y - e x
    rw [hQ,e.right_inv hy]
  have hInv : ContDiffOn ℝ ∞ (e ∘ Q.symm) Q.target := by
    have hc : ContDiff ℝ ∞ (fun y : E => y + e x) := contDiff_id.add contDiff_const
    refine hc.contDiffOn.congr ?_
    intro y hy
    have hyQ := Q.right_inv hy
    rw [hQ] at hyQ
    exact sub_eq_iff_eq_add.mp hyQ
  exact ⟨hx,hQx,hEq,hFor,hInv⟩

/-- The zero-dimensional inclusion is the actual constant map to the
original fixed point, including its true zero manifold differential. -/
theorem actualFixedCircleOrbit_inclusion_smooth_zero (x : M) (h : pointStabilizer P x = ⊤) :
    letI := actualFixedCircleOrbitZeroChartedSpace P x h
    let i : AddAction.orbit (AddCircle P) x → M := Subtype.val
    ContMDiff I₀ IM ∞ i ∧ ∀ y : AddAction.orbit (AddCircle P) x, mfderiv I₀ IM i y = 0 := by
  letI := actualFixedCircleOrbitZeroChartedSpace P x h
  letI := actualFixedCircleOrbit_zero_isManifold P x h
  have hi : (Subtype.val : AddAction.orbit (AddCircle P) x → M) = fun _ => x :=
    funext (fun y => congrArg Subtype.val (fixedOrbit_eq_point P x h y))
  change ContMDiff I₀ IM ∞ (Subtype.val : AddAction.orbit (AddCircle P) x → M) ∧
    ∀ y : AddAction.orbit (AddCircle P) x,
      mfderiv I₀ IM (Subtype.val : AddAction.orbit (AddCircle P) x → M) y = 0
  rw [hi]
  exact ⟨contMDiff_const, fun _ => mfderiv_const⟩

#print axioms actualFixedCircleOrbit_zero_isManifold
#print axioms actualFixedCircleCoset_zero_isManifold
#print axioms actualFixedCircleCosetOrbitDiffeomorph
#print axioms actualFixedCircleCosetOrbitDiffeomorph_apply_mk
#print axioms actualFixedCircleAmbientChart_spec
#print axioms actualFixedCircleOrbit_inclusion_smooth_zero

end CannasHarness.Smooth.Chapter23CircleOrbitPeriod
