import CannasHarness.Chapter18LocalPotentialContinuousStripLift
import Mathlib.Topology.Path

/-! The actual transport along continuous paths, its locally prescribed
endpoint variation, and invariance under fixed-endpoint continuous homotopy. -/

set_option autoImplicit false

open Filter Set
open scoped Topology unitInterval

namespace CannasHarness.Smooth.Ch18PathPrimitive

variable {X B : Type*} [TopologicalSpace X] [TopologicalSpace B]

theorem actual_local_potential_path_lift_exists (A : LocalPotentialAtlas X)
    {p q : X} (γ : Path p q) :
    ∃ L : I → ℝ, A.CarriesOn (γ : I → X) univ L ∧ L 0 = 0 := by
  let F : I × Unit → X := fun z => γ z.1
  have hF : Continuous F := γ.continuous.comp continuous_fst
  obtain ⟨W,_,hW,L,hL,h0⟩ := actual_local_potential_lift_continuous_strip A F hF p
    (fun _ => γ.source) ()
  let G : I → I × Unit := fun t => (t,())
  have hG : Continuous G := continuous_id.prodMk continuous_const
  have hMap : MapsTo G univ (univ ×ˢ W) := fun _ _ => ⟨mem_univ _,hW⟩
  exact ⟨L ∘ G,hL.comp hG.continuousOn hMap,h0 () hW⟩

noncomputable def actualPathPotentialLift (A : LocalPotentialAtlas X) {p q : X}
    (γ : Path p q) : I → ℝ := Classical.choose (actual_local_potential_path_lift_exists A γ)

theorem actual_path_potential_lift_spec (A : LocalPotentialAtlas X) {p q : X}
    (γ : Path p q) :
    A.CarriesOn (γ : I → X) univ (actualPathPotentialLift A γ) ∧
      actualPathPotentialLift A γ 0 = 0 :=
  Classical.choose_spec (actual_local_potential_path_lift_exists A γ)

/-- The integral defined by continuation of local potentials, not a claimed
velocity integral for an arbitrary continuous (possibly nonrectifiable) path. -/
noncomputable def actualContinuousPathIntegral (A : LocalPotentialAtlas X) {p q : X}
    (γ : Path p q) : ℝ := actualPathPotentialLift A γ 1

theorem actual_continuous_path_integral_of_carry (A : LocalPotentialAtlas X) {p q : X}
    (γ : Path p q) (L : I → ℝ) (hL : A.CarriesOn (γ : I → X) univ L) (h0 : L 0 = 0) :
    actualContinuousPathIntegral A γ = L 1 := by
  exact congrFun ((actual_path_potential_lift_spec A γ).1.unique_univ γ.continuous hL
    ((actual_path_potential_lift_spec A γ).2.trans h0.symm)) 1

def actualStripPath (F : I × B → X) (hF : Continuous F) (p : X)
    (h0 : ∀ y, F (0,y) = p) (y : B) : Path p (F (1,y)) where
  toFun := fun t => F (t,y)
  continuous_toFun := hF.comp (continuous_id.prodMk continuous_const)
  source' := h0 y
  target' := rfl

theorem actual_path_integral_is_potential_at_strip_endpoint (A : LocalPotentialAtlas X)
    (F : I × B → X) (hF : Continuous F) (p : X) (h0 : ∀ y, F (0,y) = p) (x : B) :
    ∃ i, F (1,x) ∈ A.domain i ∧
      (fun y => actualContinuousPathIntegral A (actualStripPath F hF p h0 y) -
        A.potential i (F (1,y))) =ᶠ[𝓝 x]
        (fun _ => actualContinuousPathIntegral A (actualStripPath F hF p h0 x) -
          A.potential i (F (1,x))) := by
  obtain ⟨W,ho,hx,L,hL,hL0⟩ := actual_local_potential_lift_continuous_strip A F hF p h0 x
  have hEq (y : B) (hy : y ∈ W) :
      actualContinuousPathIntegral A (actualStripPath F hF p h0 y) = L (1,y) := by
    let G : I → I × B := fun t => (t,y)
    have hG : Continuous G := continuous_id.prodMk continuous_const
    have hMap : MapsTo G univ (univ ×ˢ W) := fun _ _ => ⟨mem_univ _,hy⟩
    exact actual_continuous_path_integral_of_carry A _ (L ∘ G)
      (hL.comp hG.continuousOn hMap) (hL0 y hy)
  let K : B → I × B := fun y => (1,y)
  have hK : Continuous K := continuous_const.prodMk continuous_id
  have hMap : MapsTo K W (univ ×ˢ W) := fun _ hy => ⟨mem_univ _,hy⟩
  obtain ⟨i,hi,he⟩ := (hL.comp hK.continuousOn hMap) x hx
  refine ⟨i,hi,?_⟩
  filter_upwards [ho.mem_nhds hx,eventually_nhdsWithin_iff.mp he] with y hy hey
  have hh := hey hy
  change L (1,y) - A.potential i (F (1,y)) = L (1,x) - A.potential i (F (1,x)) at hh
  simpa only [hEq y hy,hEq x hx] using hh

/-- Any continuous fixed-endpoint family over a preconnected parameter space
has exactly one endpoint integral. The domain may include both time endpoints. -/
theorem actual_path_integral_invariant_in_continuous_family [PreconnectedSpace B]
    (A : LocalPotentialAtlas X) (F : I × B → X) (hF : Continuous F)
    (p q : X) (h0 : ∀ y, F (0,y) = p) (h1 : ∀ y, F (1,y) = q)
    (x y : B) :
    actualContinuousPathIntegral A (actualStripPath F hF p h0 x) =
      actualContinuousPathIntegral A (actualStripPath F hF p h0 y) := by
  apply scalar_locally_constant_eq _ _ x y
  intro z
  obtain ⟨i,_,he⟩ := actual_path_integral_is_potential_at_strip_endpoint A F hF p h0 z
  filter_upwards [he] with w hw
  have hwp : A.potential i (F (1,w)) = A.potential i (F (1,z)) := by rw [h1 w,h1 z]
  exact sub_left_inj.mp (hw.trans (congrArg (fun r =>
    actualContinuousPathIntegral A (actualStripPath F hF p h0 z) - r) hwp.symm))

/-- Equality of actual transports when two paths are joined by a continuous
endpoint-preserving homotopy. The homotopy is not required to be smooth. -/
theorem actual_path_integral_invariant_under_continuous_endpoint_homotopy
    (A : LocalPotentialAtlas X) {p q : X} (γ δ : Path p q) (F : I × I → X)
    (hF : Continuous F) (h0 : ∀ s, F (0,s) = p) (h1 : ∀ s, F (1,s) = q)
    (hγ : ∀ t, F (t,0) = γ t) (hδ : ∀ t, F (t,1) = δ t) :
    actualContinuousPathIntegral A γ = actualContinuousPathIntegral A δ := by
  let Lγ := actualPathPotentialLift A γ
  let Lδ := actualPathPotentialLift A δ
  have eγ : ((actualStripPath F hF p h0 (0 : I)) : I → X) = γ := funext hγ
  have eδ : ((actualStripPath F hF p h0 (1 : I)) : I → X) = δ := funext hδ
  have hγEq := actual_continuous_path_integral_of_carry A (actualStripPath F hF p h0 0) Lγ
    (eγ.symm ▸ (actual_path_potential_lift_spec A γ).1) (actual_path_potential_lift_spec A γ).2
  have hδEq := actual_continuous_path_integral_of_carry A (actualStripPath F hF p h0 1) Lδ
    (eδ.symm ▸ (actual_path_potential_lift_spec A δ).1) (actual_path_potential_lift_spec A δ).2
  exact hγEq.symm.trans ((actual_path_integral_invariant_in_continuous_family
    A F hF p q h0 h1 0 1).trans hδEq)

#print axioms actual_local_potential_path_lift_exists
#print axioms actual_continuous_path_integral_of_carry
#print axioms actual_path_integral_is_potential_at_strip_endpoint
#print axioms actual_path_integral_invariant_in_continuous_family
#print axioms actual_path_integral_invariant_under_continuous_endpoint_homotopy

end CannasHarness.Smooth.Ch18PathPrimitive
