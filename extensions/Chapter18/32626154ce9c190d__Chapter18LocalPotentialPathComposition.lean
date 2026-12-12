import CannasHarness.Chapter18LocalPotentialEndpointHomotopy
import Mathlib.Topology.Connected.LocPathConnected

/-! The genuine path normalization is compatible with actual Path.trans, and
over a local domain it is the literal potential difference. -/

set_option autoImplicit false

open Filter Set
open scoped Topology unitInterval

namespace CannasHarness.Smooth.Ch18PathPrimitive

variable {X : Type*} [TopologicalSpace X]

private noncomputable def leftHalf (t : I) : I :=
  ⟨(t : ℝ) / 2, ⟨by linarith [t.2.1],by linarith [t.2.2]⟩⟩

private noncomputable def rightHalf (t : I) : I :=
  ⟨((t : ℝ) + 1) / 2, ⟨by linarith [t.2.1],by linarith [t.2.2]⟩⟩

private theorem leftHalf_continuous : Continuous leftHalf :=
  (continuous_subtype_val.div_const (2 : ℝ)).subtype_mk _

private theorem rightHalf_continuous : Continuous rightHalf :=
  ((continuous_subtype_val.add continuous_const).div_const (2 : ℝ)).subtype_mk _

private theorem leftHalf_zero : leftHalf 0 = 0 := by
  apply Subtype.ext
  norm_num [leftHalf]

private theorem rightHalf_one : rightHalf 1 = 1 := by
  apply Subtype.ext
  norm_num [rightHalf]

private theorem halves_meet : leftHalf 1 = rightHalf 0 := by
  apply Subtype.ext
  norm_num [leftHalf,rightHalf]

private theorem path_trans_leftHalf {p q r : X} (γ : Path p q) (δ : Path q r) (t : I) :
    (γ.trans δ) (leftHalf t) = γ t := by
  have h : ((leftHalf t : I) : ℝ) ≤ 1 / 2 := by
    change (t : ℝ) / 2 ≤ 1 / 2
    linarith [t.2.2]
  rw [Path.trans_apply,dif_pos h]
  apply congrArg (γ : I → X)
  apply Subtype.ext
  change 2 * ((t : ℝ) / 2) = (t : ℝ)
  ring

private theorem path_trans_rightHalf {p q r : X} (γ : Path p q) (δ : Path q r) (t : I) :
    (γ.trans δ) (rightHalf t) = δ t := by
  rcases eq_or_lt_of_le t.2.1 with ht | ht
  · have ht' : t = 0 := Subtype.ext ht.symm
    subst t
    rw [← halves_meet,path_trans_leftHalf,γ.target,δ.source]
  · have h : ¬ ((rightHalf t : I) : ℝ) ≤ 1 / 2 := by
      change ¬ ((t : ℝ) + 1) / 2 ≤ 1 / 2
      linarith
    rw [Path.trans_apply,dif_neg h]
    apply congrArg (δ : I → X)
    apply Subtype.ext
    change 2 * (((t : ℝ) + 1) / 2) - 1 = (t : ℝ)
    ring

theorem LocalPotentialAtlas.CarriesOn.subtract_constant
    {Y : Type*} [TopologicalSpace Y] {A : LocalPotentialAtlas X}
    {F : Y → X} {K : Set Y} {L : Y → ℝ} (hL : A.CarriesOn F K L) (c : ℝ) :
    A.CarriesOn F K (fun x => L x - c) := by
  intro x hx
  obtain ⟨i,hi,he⟩ := hL x hx
  refine ⟨i,hi,?_⟩
  filter_upwards [he] with y hy
  change L y - A.potential i (F y) = L x - A.potential i (F x) at hy
  linarith

/-- This uses the actual stock path concatenation rather than an assumed
additivity of path transport. -/
theorem actual_continuous_path_integral_trans (A : LocalPotentialAtlas X)
    {p q r : X} (γ : Path p q) (δ : Path q r) :
    actualContinuousPathIntegral A (γ.trans δ) =
      actualContinuousPathIntegral A γ + actualContinuousPathIntegral A δ := by
  let L := actualPathPotentialLift A (γ.trans δ)
  have hL := actual_path_potential_lift_spec A (γ.trans δ)
  have hL0 : L 0 = 0 := hL.2
  have hLγ := hL.1.comp leftHalf_continuous.continuousOn
    (mapsTo_univ leftHalf (univ : Set I))
  have hLδ := hL.1.comp rightHalf_continuous.continuousOn
    (mapsTo_univ rightHalf (univ : Set I))
  rw [show ((γ.trans δ : Path p r) : I → X) ∘ leftHalf = γ from
    funext (path_trans_leftHalf γ δ)] at hLγ
  rw [show ((γ.trans δ : Path p r) : I → X) ∘ rightHalf = δ from
    funext (path_trans_rightHalf γ δ)] at hLδ
  have hγ0 : (L ∘ leftHalf) 0 = 0 := by
    simp only [Function.comp_apply,leftHalf_zero,hL0]
  have hγ := actual_continuous_path_integral_of_carry A γ (L ∘ leftHalf) hLγ hγ0
  have hδ := actual_continuous_path_integral_of_carry A δ
    (fun t => L (rightHalf t) - L (rightHalf 0)) (hLδ.subtract_constant (L (rightHalf 0)))
    (sub_self _)
  change actualContinuousPathIntegral A γ = L (leftHalf 1) at hγ
  rw [halves_meet] at hγ
  rw [rightHalf_one] at hδ
  change L 1 = _
  linarith

/-- Within a genuine potential patch, continuous transport reduces to the
actual endpoint values of its potential. -/
theorem actual_continuous_path_integral_in_potential_patch (A : LocalPotentialAtlas X)
    {p q : X} (γ : Path p q) (i : X) (hγ : ∀ t, γ t ∈ A.domain i) :
    actualContinuousPathIntegral A γ = A.potential i q - A.potential i p := by
  let L := fun t => A.potential i (γ t) - A.potential i p
  have hL : A.CarriesOn (γ : I → X) univ L := by
    intro t _
    refine ⟨i,hγ t,Eventually.of_forall fun s => ?_⟩
    dsimp only [L]
    ring
  have h0 : L 0 = 0 := by simp [L]
  exact (actual_continuous_path_integral_of_carry A γ L hL h0).trans (by simp [L])

/-- If actual continuous path transport is independent of the path taken,
one gets coherent potential values by choosing one genuine based path to
each point; local compatibility follows from actual concatenation. -/
theorem actual_path_independent_transport_gives_local_potential_values
    [LocPathConnectedSpace X] (A : LocalPotentialAtlas X) (p : X) (P : ∀ x, Path p x)
    (hIndep : ∀ (x : X) (γ δ : Path p x),
      actualContinuousPathIntegral A γ = actualContinuousPathIntegral A δ) :
    let K := fun x => actualContinuousPathIntegral A (P x) - actualContinuousPathIntegral A (P p)
    A.CarriesOn id univ K ∧ K p = 0 := by
  dsimp only
  refine ⟨?_,sub_self _⟩
  intro x _
  refine ⟨x,A.mem_domain x,?_⟩
  rw [nhdsWithin_univ]
  filter_upwards [pathComponentIn_mem_nhds ((A.isOpen_domain x).mem_nhds (A.mem_domain x))]
    with y hy
  obtain ⟨δ,hδ⟩ : JoinedIn (A.domain x) x y := hy
  have h := (hIndep y (P y) ((P x).trans δ)).trans
    (actual_continuous_path_integral_trans A (P x) δ)
  rw [actual_continuous_path_integral_in_potential_patch A δ x hδ] at h
  change (actualContinuousPathIntegral A (P y) - actualContinuousPathIntegral A (P p)) -
    A.potential x y = (actualContinuousPathIntegral A (P x) - actualContinuousPathIntegral A (P p)) -
      A.potential x x
  linarith

#print axioms actual_continuous_path_integral_trans
#print axioms actual_continuous_path_integral_in_potential_patch
#print axioms actual_path_independent_transport_gives_local_potential_values

end CannasHarness.Smooth.Ch18PathPrimitive
