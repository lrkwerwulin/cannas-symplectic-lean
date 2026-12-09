import CannasHarness.CodexAIGCChapter22AbelianMoment
import CannasHarness.CodexAIGCUnnumbered27CP1DualMoment
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Calculus.MeanValue

/-! Cannas da Silva §22.1 PDF 142:b005: an actual circle generator's
scalar Hamiltonian yields the native circle-dual equivariant moment map. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped Manifold ContDiff

namespace CannasHarness.Smooth.Ch22CircleScalar
open Ch22AbelianMoment Ch27CP1Moment
local notation "C" => EuclideanSpace ℝ (Fin 1)
local notation "J" => 𝓡 1
local notation "R" => 𝓘(ℝ,ℝ)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I" => 𝓘(ℝ,E)

private theorem expansion (Y : C) : unitAngularCovector Y • cp1CircleGenerator = Y := by
  have hsurj : Function.Surjective unitAngularCovector := by
    intro t
    refine ⟨t • cp1CircleGenerator, ?_⟩
    rw [map_smul, unitAngularCovector_apply_generator, smul_eq_mul, mul_one]
  have hinj : Function.Injective unitAngularCovector :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
      rw [finrank_euclideanSpace_fin, Module.finrank_self])).2 hsurj
  apply hinj
  rw [map_smul, unitAngularCovector_apply_generator, smul_eq_mul, mul_one]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private theorem first_smul (η : Form E M 2) (p : M) (t : ℝ) (a v : E) :
    η.eval₂ p (t • a) v = t * η.eval₂ p a v := by
  let w : E [⋀^Fin 2]→L[ℝ] ℝ := η p
  have he (b : E) : Function.update (![a,v] : Fin 2 → E) 0 b = ![b,v] := by
    funext j
    fin_cases j <;> simp [Function.update]
  have h := w.toAlternatingMap.map_update_smul (![a,v] : Fin 2 → E) 0 t a
  change w (Function.update (![a,v] : Fin 2 → E) 0 (t • a)) =
    t * w (Function.update (![a,v] : Fin 2 → E) 0 a) at h
  rw [he, he] at h
  exact h

theorem scalar_invariant (ψ : SmoothAction C Circle E M) (w : SymplecticForm E M) (H : M → ℝ)
    (hH : ContMDiff I R ∞ H)
    (hEq : ∀ (p : M) (v : TangentSpace I p),
      mfderiv I R H p v = w.form.eval₂ p (ψ.fundamental cp1CircleGenerator p) v) : ∀ (g : Circle) (p : M), H (ψ.action g p) = H p := by
  intro g p
  let F (x : M) (t : ℝ) := H (ψ.action (Circle.exp t) x)
  have act (x : M) : ContMDiff J I ∞ (fun g : Circle ↦ ψ.action g x) :=
    ψ.smooth.comp (contMDiff_id.prodMk contMDiff_const)
  have fs (x : M) : ContDiff ℝ ∞ (F x) :=
    (hH.comp ((act x).comp (contMDiff_circleExp (m := ∞)))).contDiff
  have fd (x : M) : deriv (F x) 0 = 0 := by
    have a : MDifferentiableAt J R (H ∘ fun g ↦ ψ.action g x) (Circle.exp 0) :=
      (hH.comp (act x)).mdifferentiableAt (by simp)
    have b : MDifferentiableAt R J Circle.exp (0 : ℝ) :=
      contMDiff_circleExp.mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0)
    have c : MDifferentiableAt I R H (ψ.action 1 x) := hH.mdifferentiableAt (by simp)
    have d : MDifferentiableAt J I (fun g ↦ ψ.action g x) (1 : Circle) :=
      (act x).mdifferentiableAt (by simp)
    have h := mfderiv_comp (0 : ℝ) a b
    have h' := mfderiv_comp (1 : Circle) c d
    change (mfderiv R R (F x) 0 : ℝ →L[ℝ] ℝ) =
      (mfderiv J R (H ∘ fun g ↦ ψ.action g x) (Circle.exp 0)).comp
        (mfderiv R J Circle.exp 0) at h
    rw [mfderiv_eq_fderiv, Circle.exp_zero, h'] at h
    have hv := congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L (1 : ℝ)) h
    rw [fderiv_apply_one_eq_deriv] at hv
    change deriv (F x) 0 = mfderiv I R H (ψ.action 1 x) (ψ.fundamental cp1CircleGenerator x) at hv
    have h1 := congrArg (fun y : M ↦ mfderiv I R H y (ψ.fundamental cp1CircleGenerator x)) (ψ.one x)
    rw [hv, h1, hEq]
    unfold Form.eval₂
    exact (w.form x).map_eq_zero_of_eq _ (by rfl) (by decide : (0 : Fin 2) ≠ 1)
  have fall (t : ℝ) : deriv (F p) t = 0 := by
    let x := ψ.action (Circle.exp t) p
    have he : F p = F x ∘ (fun s : ℝ ↦ s - t) := by
      funext s
      change H (ψ.action (Circle.exp s) p) =
        H (ψ.action (Circle.exp (s - t)) (ψ.action (Circle.exp t) p))
      rw [← ψ.mul, ← Circle.exp_add, sub_add_cancel]
    have hz : HasDerivAt (F x) 0 ((fun s : ℝ ↦ s - t) t) := by
      change HasDerivAt (F x) 0 (t-t)
      rw [sub_self]
      simpa only [fd x] using ((fs x).differentiable (by simp) 0).hasDerivAt
    have hs := hz.scomp (h := fun s ↦ s - t) t ((hasDerivAt_id t).sub_const t)
    rw [he]
    simpa using hs.deriv
  obtain ⟨t, rfl⟩ := Circle.exp_surjective g
  have h := is_const_of_deriv_eq_zero ((fs p).differentiable (by simp)) fall t 0
  change H (ψ.action (Circle.exp t) p) = H (ψ.action (Circle.exp 0) p) at h
  rwa [Circle.exp_zero, ψ.one] at h

def scalarMoment (H : M → ℝ) (p : M) : C →L[ℝ] ℝ :=
  H p • unitAngularCovector

omit [TopologicalSpace M] in
theorem scalarMoment_at_generator (H : M → ℝ) (p : M) : scalarMoment H p cp1CircleGenerator = H p := by
  change H p * unitAngularCovector cp1CircleGenerator = H p
  rw [unitAngularCovector_apply_generator, mul_one]

theorem scalarMoment_isMomentMap (ψ : SmoothAction C Circle E M) (w : SymplecticForm E M) (H : M → ℝ)
    (hH : ContMDiff I R ∞ H)
    (hEq : ∀ (p : M) (v : TangentSpace I p),
      mfderiv I R H p v = w.form.eval₂ p (ψ.fundamental cp1CircleGenerator p) v) : IsMomentMap ψ w (scalarMoment H) := by
  apply isMomentMap_iff_invariant.mpr
  refine ⟨?_, ?_, ?_⟩
  · let L : ℝ →L[ℝ] (C →L[ℝ] ℝ) := (ContinuousLinearMap.id ℝ ℝ).smulRight unitAngularCovector
    exact L.contMDiff.comp hH
  · intro Y p v
    let Y' : C := Y
    let t := unitAngularCovector Y'
    let K : ℝ →L[ℝ] ℝ := t • ContinuousLinearMap.id ℝ ℝ
    have hf : (fun q : M => scalarMoment H q Y) = K ∘ H := by
      funext q
      change H q * t = t * H q
      exact mul_comm _ _
    let L : C →L[ℝ] E := mfderiv J I (fun g : Circle => ψ.action g p) 1
    have he : (ψ.fundamental Y p : E) = t • (ψ.fundamental cp1CircleGenerator p : E) := by
      change L Y' = t • L cp1CircleGenerator
      rw [← map_smul, expansion]
    let dH : E →L[ℝ] ℝ := mfderiv I R H p
    have hd : (mfderiv I R (fun q : M => scalarMoment H q Y) p : E →L[ℝ] ℝ) = K.comp dH := by
      have hk : MDifferentiableAt R R K (H p) := K.differentiableAt.mdifferentiableAt
      have hh : MDifferentiableAt I R H p := hH.mdifferentiableAt (by simp)
      rw [hf, mfderiv_comp p hk hh, mfderiv_eq_fderiv, K.fderiv]
      rfl
    let F : E := ψ.fundamental Y p
    change (mfderiv I R (fun q : M => scalarMoment H q Y) p : E →L[ℝ] ℝ) v =
      Form.eval₂ w.form p F v
    change F = _ at he
    erw [hd, he, first_smul]
    change t * dH v = t * Form.eval₂ w.form p (ψ.fundamental cp1CircleGenerator p) v
    exact congrArg (fun s : ℝ ↦ t * s) (hEq p v)
  · intro g p
    unfold scalarMoment
    rw [scalar_invariant ψ w H hH hEq g p]

/-- Definitions 21.6 and 22.1 agree for the actual circle with the
unit angular generator and no independently assumed invariance. -/
theorem isHamiltonian_iff_generator (ψ : SmoothAction C Circle E M)
    (w : SymplecticForm E M) :
    ψ.IsHamiltonian w ↔ ψ.IsHamiltonianWithGenerator w cp1CircleGenerator := by
  constructor
  · rintro ⟨hs, μ, hm⟩
    let L := ContinuousLinearMap.apply ℝ ℝ (cp1CircleGenerator : C)
    exact ⟨hs, fun p ↦ μ p cp1CircleGenerator, L.contMDiff.comp hm.smooth,
      hm.hamiltonian cp1CircleGenerator⟩
  · rintro ⟨hs, H, hH, hEq⟩
    exact ⟨hs, scalarMoment H, scalarMoment_isMomentMap ψ w H hH hEq⟩

#print axioms isHamiltonian_iff_generator

#print axioms scalar_invariant
#print axioms scalarMoment_at_generator
#print axioms scalarMoment_isMomentMap
end CannasHarness.Smooth.Ch22CircleScalar
