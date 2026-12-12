import CannasHarness.Chapter10NativeContactVolume
import CannasHarness.Chapter10NativeManifoldOrientation
import CannasHarness.Chapter10GlobalContactCoorientation

/-!
# Cannas §10.1: the cooriented contact manifold is genuinely oriented

Print58/PDF66:b002, final implication to orientability of M. The output
uses actual Mathlib tangent Orientation rays with proved local constancy
under real native chart tangent equivalences. A nowhere-zero top form is
constructed first, but is not silently substituted for the orientation.
-/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open Set
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch10ContactOrientability
open Ch10NativeContactVolume Ch10NativeManifoldOrientation
open Ch10GlobalContactCoorientation
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M]

/-- The exact literal volume gives actual, locally coherent tangent
orientations, not just pointwise nonzero alternating tensors. -/
def contactManifoldOrientation (H : ContactStructure E M) (n : ℕ)
    (hd : Module.finrank ℝ E = 2*n+1) (α : Form E M 1)
    (hα : IsDefiningFormOn H.hyperplanes α univ) :
    NativeManifoldOrientation (E := E) (M := M) (2*n+1) :=
  manifoldOrientationOfTopForm hd (contactVolume α n)
    (contactVolume_smooth α (by intro p; simpa using hα.1 p) n)
    (contactVolume_nonzero H n hd α hα)

/-- A globally defined contact form orients the given original contact
manifold in its actual dimension. The empty-manifold case is explicit. -/
theorem global_defining_form_orientable (H : ContactStructure E M) (α : Form E M 1)
    (hα : IsDefiningFormOn H.hyperplanes α univ) :
    Nonempty (NativeManifoldOrientation (E := E) (M := M) (Module.finrank ℝ E)) := by
  classical
  by_cases hM : Nonempty M
  · letI := hM
    obtain ⟨n,hn⟩ := ch10_contact_odd_dimension H
    have hd : Module.finrank ℝ E = 2*n+1 := by omega
    have O := contactManifoldOrientation H n hd α hα
    exact ⟨by simpa only [← hd] using O⟩
  · letI : IsEmpty M := not_nonempty_iff.mp hM
    refine ⟨{ dimension := rfl,atPoint := fun x => isEmptyElim x,locally_constant := ?_ }⟩
    intro x
    exact isEmptyElim x

/-- The final printed implication, using the already-proved exact
coorientation/global-form criterion. No orientation or global volume
is supplied as a premise. -/
theorem cooriented_contact_orientable [T2Space M] [SecondCountableTopology M]
    (H : ContactStructure E M) (O : ContactCoorientation H) :
    Nonempty (NativeManifoldOrientation (E := E) (M := M) (Module.finrank ℝ E)) := by
  obtain ⟨α,_,hDef,_⟩ := exists_global_positive_defining_form H O
  exact global_defining_form_orientable H α hDef

#print axioms contactManifoldOrientation
#print axioms global_defining_form_orientable
#print axioms cooriented_contact_orientable
end CannasHarness.Smooth.Ch10ContactOrientability
