import CannasHarness.Chapter30ActualOriginalPhaseMomentFactor
import CannasHarness.Chapter30ActualLiouvilleTopWedge
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! The actual native regular moment kernel is coisotropic:
its orthogonal is exactly the image of the actual group orbit jet.
The proof uses the original signed Hamiltonian equation, the true
invariant moment, and finite-dimensional double-dual evaluation. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
noncomputable section
open Set Function Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualPhaseTangentReduction
open Ch30ActualTopWedge Ch30ActualFreePhaseReduction

variable {G D E M : Type*} [CommGroup G]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] [ChartedSpace D G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "ID" => 𝓘(ℝ,D)
local notation "IE" => 𝓘(ℝ,E)
local notation "TD" => (D→L[ℝ]ℝ)
local notation "Iμ" => 𝓘(ℝ,TD)

def actualNativePhaseMomentJet (μ : M→TD) (p : M) : E→L[ℝ]TD :=
  mfderiv IE Iμ μ p

def actualNativePhaseOrbitJet (ψ : SmoothAction D G E M) (p : M) : D→L[ℝ]E :=
  mfderiv ID IE (fun a : G=>ψ.action a p) (1:G)

def actualNativePhaseTwoBilinear (w : SymplecticForm E M) (p : M) : LinearMap.BilinForm ℝ E :=
  actualAlternatingTwoBilin (w.form p).toAlternatingMap

theorem actual_native_phase_signed_moment_jet
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
    (μ : M→TD) (hμ : IsMomentMap ψ w μ) (p : M) (a : D) (v : E) :
    actualNativePhaseMomentJet (E:=E) μ p v a =
      actualNativePhaseTwoBilinear w p (actualNativePhaseOrbitJet ψ p a) v := by
  let J := actualNativePhaseMomentJet (E:=E) μ p
  let e : TD→L[ℝ]ℝ := ContinuousLinearMap.apply ℝ ℝ a
  have hJ : HasMFDerivAt IE Iμ μ p J := (hμ.smooth.mdifferentiableAt (by simp)).hasMFDerivAt
  have hC : HasMFDerivAt IE 𝓘(ℝ,ℝ) (fun x : M=>μ x a) p (e.comp J) :=
    e.hasFDerivAt.hasMFDerivAt.comp p hJ
  exact (DFunLike.congr_fun hC.mfderiv v).symm.trans (hμ.hamiltonian a p v)

theorem actual_native_phase_orbit_jet_in_level_kernel
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
    (μ : M→TD) (hμ : IsMomentMap ψ w μ) (p : M) (a : D) :
    actualNativePhaseMomentJet (E:=E) μ p (actualNativePhaseOrbitJet ψ p a)=0 := by
  let f : G→M := fun g=>ψ.action g p
  have hf : ContMDiff ID IE ∞ f := ψ.smooth.comp (contMDiff_id.prodMk contMDiff_const)
  have h₀ : f 1=p := ψ.one p
  have hC : μ∘f=(fun _ : G=>μ p) := funext fun g=>
    actual_original_phase_moment_action_invariant ψ w μ hμ g p
  have hd := mfderiv_comp (1:G) (hμ.smooth.mdifferentiableAt (by simp))
    (hf.mdifferentiableAt (by simp))
  rw [hC, mfderiv_const,h₀] at hd
  exact (DFunLike.congr_fun hd a).symm

variable [FiniteDimensional ℝ D]

/-- There are no spurious null directions on the actual level:
the orthogonal of the constraint kernel is precisely the actual
orbit tangent, with its parameter in the original Lie model. -/
theorem actual_native_phase_moment_kernel_orthogonal_eq_orbit
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
    (μ : M→TD) (hμ : IsMomentMap ψ w μ) (p : M)
    (hR : Surjective (actualNativePhaseMomentJet (E:=E) μ p)) (u : E) :
    (∀ v : E,actualNativePhaseMomentJet (E:=E) μ p v=0 →
      actualNativePhaseTwoBilinear w p u v=0) ↔
      ∃ a : D, actualNativePhaseOrbitJet ψ p a=u := by
  let J := actualNativePhaseMomentJet (E:=E) μ p
  let L := actualNativePhaseOrbitJet ψ p
  let B := actualNativePhaseTwoBilinear w p
  have hPair (a : D) (v : E) : J v a=B (L a) v :=
    actual_native_phase_signed_moment_jet ψ w μ hμ p a v
  constructor
  · intro h
    obtain ⟨r,hr⟩ := J.toLinearMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hR)
    have hJr (x : TD) : J (r x)=x := DFunLike.congr_fun hr x
    let e : Module.Dual ℝ D ≃ₗ[ℝ] TD := LinearMap.toContinuousLinearMap
    let c : Module.Dual ℝ (Module.Dual ℝ D) := ((B u).comp r).comp e.toLinearMap
    let a : D := (Module.evalEquiv ℝ D).symm c
    have hE (x : TD) : x a=B u (r x) := by
      have he := Module.apply_evalEquiv_symm_apply ℝ D (e.symm x) c
      change (e.symm x) a=B u (r (e (e.symm x))) at he
      have he' : (e.symm x) a = x a := rfl
      rwa [he',e.apply_symm_apply] at he
    have hB (v : E) : B u v=B (L a) v := by
      have hv : J (v-r (J v))=0 := by rw [map_sub,hJr,sub_self]
      have hV : B u (v-r (J v))=0 := h _ hv
      rw [map_sub,sub_eq_zero] at hV
      exact hV.trans ((hE (J v)).symm.trans (hPair a v))
    refine ⟨a,?_⟩
    have hZ : u-L a=0 := by
      apply w.isSymplectic.2.2 p (u-L a)
      intro v
      change B (u-L a) v=0
      rw [map_sub,LinearMap.sub_apply,hB,sub_self]
    exact (sub_eq_zero.mp hZ).symm
  · rintro ⟨a,rfl⟩ v hv
    exact (hPair a v).symm.trans (DFunLike.congr_fun hv a)

#print axioms actual_native_phase_signed_moment_jet
#print axioms actual_native_phase_orbit_jet_in_level_kernel
#print axioms actual_native_phase_moment_kernel_orthogonal_eq_orbit
end CannasHarness.Smooth.Ch30ActualPhaseTangentReduction
