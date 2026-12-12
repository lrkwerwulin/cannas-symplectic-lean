import CannasHarness.Chapter30ActualNativeOrbitTranslation
import CannasHarness.Chapter30ActualRegularBookFiniteOrbitGerm
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! The literal orbit product being a native local diffeomorphism
on the whole source forces the original Hamiltonian moment
derivative to be surjective at every source projection point.
No regularity on a target neighborhood is supplied. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open Set Function Topology TopologicalSpace Manifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30IndependentUpstairsDensity
open Ch30ActualNativeOrbitWindow Ch30FiniteStabilizerChart

variable {G D B E X M : Type*} [CommGroup G]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] [ChartedSpace D G] [TopologicalSpace X] [ChartedSpace B X]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "ID" => 𝓘(ℝ,D)
local notation "IB" => 𝓘(ℝ,B)
local notation "IE" => 𝓘(ℝ,E)
local notation "TD" => (D→L[ℝ]ℝ)
local notation "Iμ" => 𝓘(ℝ,TD)

/-- Native Hamiltonian sign and finite-dimensional duality:
an injective original orbit jet forces a surjective moment jet. -/
theorem actual_original_injective_orbit_jet_moment_surjective
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
    (μ : M→TD) (hμ : IsMomentMap ψ w μ) (p : M)
    (hIn : Injective (mfderiv ID IE (fun g : G=>ψ.action g p) (1:G) : D→L[ℝ]E)) :
    Surjective (mfderiv IE Iμ μ p : E→L[ℝ]TD) := by
  let L : D→L[ℝ]E := mfderiv ID IE (fun g : G=>ψ.action g p) (1:G)
  let J : E→L[ℝ]TD := mfderiv IE Iμ μ p
  have hJ : HasMFDerivAt IE Iμ μ p J := (hμ.smooth.mdifferentiableAt (by simp)).hasMFDerivAt
  have hFormula (x : D) (v : E) : J v x=Form.eval₂ w.form p (L x) v := by
    let A : TD→L[ℝ]ℝ := ContinuousLinearMap.apply ℝ ℝ x
    have d : HasMFDerivAt IE 𝓘(ℝ,ℝ) (fun q : M=>μ q x) p (A.comp J) :=
      A.hasFDerivAt.hasMFDerivAt.comp p hJ
    exact (DFunLike.congr_fun d.mfderiv v).symm.trans (hμ.hamiltonian x p v)
  let e : Module.Dual ℝ D ≃ₗ[ℝ] TD := LinearMap.toContinuousLinearMap
  let J₀ : E →ₗ[ℝ] Module.Dual ℝ D := e.symm.toLinearMap.comp J.toLinearMap
  have hApply (v : E) (x : D) : J₀ v x=J v x := rfl
  have hFlip : Injective J₀.flip := by
    intro x y hxy
    have hxy' : J₀.flip (x-y)=0 := by rw [map_sub,hxy,sub_self]
    have hx : L (x-y)=0 := by
      apply w.isSymplectic.2.2 p (L (x-y))
      intro v
      have hh : J v (x-y)=0 := by
        rw [←hApply]
        exact DFunLike.congr_fun hxy' v
      exact (hFormula (x-y) v).symm.trans hh
    exact sub_eq_zero.mp (hIn (hx.trans (map_zero L).symm))
  intro a
  obtain ⟨v,hv⟩ := (LinearMap.flip_injective_iff₂.mp hFlip) (e.symm a)
  have he : e (J₀ v)=J v := e.apply_symm_apply (J v)
  exact ⟨v,he.symm.trans ((congrArg e hv).trans (e.apply_symm_apply a))⟩

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ E] [IsManifold IE ∞ M] in
/-- Every original orbit jet in the image of a native local
diffeomorphic phase product is injective, not merely the center jet. -/
theorem actual_native_phase_product_injective_orbit_jet
    (ψ : SmoothAction D G E M) (s : X→M)
    (hF : IsLocalDiffeomorph ((ID).prod (IB)) IE ∞ (fun t : G×X=>ψ.action t.1 (s t.2)))
    (hmul : ContMDiff ((ID).prod (ID)) ID ∞ (fun t : G×G=>t.1*t.2))
    (g : G) (x : X) :
    Injective (mfderiv ID IE (fun t : G=>ψ.action t (ψ.action g (s x))) (1:G) : D→L[ℝ]E) := by
  let F : G×X→M := fun t=>ψ.action t.1 (s t.2)
  let b : G→G×X := fun t=>(t,x)
  let J₁ : D→L[ℝ](D×B) := (ContinuousLinearMap.id ℝ D).prod (0:D→L[ℝ]B)
  let C := actualNativeGroupLeftTranslation g hmul
  let LC : D≃L[ℝ]D := C.isLocalDiffeomorph.mfderivToContinuousLinearEquiv (by simp) (1:G)
  let LF : (D×B)≃L[ℝ]E := hF.mfderivToContinuousLinearEquiv (by simp) (b (C (1:G)))
  have hB : HasMFDerivAt ID ((ID).prod (IB)) b (C (1:G)) J₁ :=
    (hasMFDerivAt_id (I:=ID) (C (1:G))).prodMk (hasMFDerivAt_const (I:=ID) (I':=IB) x (C (1:G)))
  have hc : HasMFDerivAt ID ID C (1:G) LC.toContinuousLinearMap :=
    (C.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt
  have hf : HasMFDerivAt ((ID).prod (IB)) IE F (b (C (1:G))) LF.toContinuousLinearMap :=
    (hF.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt
  have hh := hf.comp (1:G) (hB.comp (1:G) hc)
  have d : (mfderiv ID IE (F ∘ (b∘C)) (1:G) : D→L[ℝ]E)=
      LF.toContinuousLinearMap.comp (J₁.comp LC.toContinuousLinearMap) := hh.mfderiv
  have hE : F ∘ (b ∘ C) = fun t=>ψ.action t (ψ.action g (s x)) := by
    funext t
    change ψ.action (g*t) (s x)=ψ.action t (ψ.action g (s x))
    rw [mul_comm g t,ψ.mul]
  have hBIn : Injective J₁ := fun u v h=>congrArg Prod.fst h
  rw [←hE,d]
  exact LF.injective.comp (hBIn.comp LC.injective)

theorem actual_original_moment_regular_on_native_phase_product
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
    (μ : M→TD) (hμ : IsMomentMap ψ w μ) (s : X→M)
    (hF : IsLocalDiffeomorph ((ID).prod (IB)) IE ∞ (fun t : G×X=>ψ.action t.1 (s t.2)))
    (hmul : ContMDiff ((ID).prod (ID)) ID ∞ (fun t : G×G=>t.1*t.2)) (g : G) (x : X) :
    Surjective (mfderiv IE Iμ μ (ψ.action g (s x)) : E→L[ℝ]TD) :=
  actual_original_injective_orbit_jet_moment_surjective ψ w μ hμ _
    (actual_native_phase_product_injective_orbit_jet ψ s hF hmul g x)

#print axioms actual_original_injective_orbit_jet_moment_surjective
#print axioms actual_native_phase_product_injective_orbit_jet
#print axioms actual_original_moment_regular_on_native_phase_product
end CannasHarness.Smooth.Ch30IndependentUpstairsDensity
