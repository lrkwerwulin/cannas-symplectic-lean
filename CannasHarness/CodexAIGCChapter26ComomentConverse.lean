import CannasHarness.CodexAIGCChapter26ComomentForward
import CannasHarness.CodexAIGCChapter21AdjointRepresentations
import CannasHarness.CodexAIGCChapter26PoissonJacobi

/-! §26.1 PDF172:b014–017: native reconstruction of the moment map
from a linear family of smooth comoment components. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold BigOperators
namespace CannasHarness.Smooth.Ch26Comoment
open Ch25Curvature Ch26HamiltonianExact

variable {D G E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "ID" => 𝓘(ℝ,D)
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IV" => 𝓘(ℝ,D →L[ℝ] ℝ)

/-- Evaluate the given linear family at a point; finite-dimensionality
makes the resulting dual element continuous. -/
def comomentDual (L : D →ₗ[ℝ] (M → ℝ)) (p : M) : D →L[ℝ] ℝ :=
  (LinearMap.proj p |>.comp L).toContinuousLinearMap

omit [TopologicalSpace M] [FiniteDimensional ℝ E] [LieGroup 𝓘(ℝ,D) ∞ G] [IsManifold 𝓘(ℝ,E) ∞ M] in
@[simp] theorem comomentDual_apply (L : D →ₗ[ℝ] (M → ℝ)) (p : M) (Y : D) :
    comomentDual L p Y = L Y p := rfl

omit [FiniteDimensional ℝ E] [LieGroup 𝓘(ℝ,D) ∞ G] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem comomentDual_smooth (L : D →ₗ[ℝ] (M → ℝ))
    (hL : ∀ Y, ContMDiff IE IR ∞ (L Y)) : ContMDiff IE IV ∞ (comomentDual L) := by
  let b := Module.finBasis ℝ D
  let c : Fin (Module.finrank ℝ D) → D →L[ℝ] ℝ := fun i => (b.coord i).toContinuousLinearMap
  have hEq : comomentDual L = fun p => ∑ i, (L (b i) p) • c i := by
    funext p
    apply ContinuousLinearMap.ext
    intro Y
    have hb := congrArg (comomentDual L p) (b.sum_repr Y)
    rw [map_sum] at hb
    simp only [map_smul] at hb
    change (∑ i, b.repr Y i • L (b i) p) = L Y p at hb
    simp only [comomentDual_apply,sum_apply,smul_apply]
    rw [← hb]
    apply Finset.sum_congr rfl
    intro i _
    change b.repr Y i * L (b i) p = L (b i) p * b.repr Y i
    ring
  rw [hEq]
  suffices ∀ t : Finset (Fin (Module.finrank ℝ D)),
      ContMDiff IE IV ∞ (fun p => ∑ i ∈ t, (L (b i) p) • c i) from this Finset.univ
  intro t
  induction t using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using
      (contMDiff_const : ContMDiff IE IV ∞ (fun _ : M => (0 : D →L[ℝ] ℝ)))
  | @insert i t hi ht =>
    simp only [Finset.sum_insert hi]
    exact ((hL (b i)).smul contMDiff_const).add ht

omit [LieGroup 𝓘(ℝ,D) ∞ G] in
theorem comomentDual_hamiltonian
    {ψ : SmoothAction D G E M} {w : SymplecticForm E M}
    {L : D →ₗ[ℝ] (M → ℝ)} (hL : IsComomentLift ψ w L)
    (Y : D) (p : M) (v : TangentSpace IE p) :
    mfderiv IE IR (fun q => comomentDual L q Y) p v =
      w.form.eval₂ p (ψ.fundamental Y p) v := by
  let H : SmoothHamiltonians E M := ⟨L Y,hL.1 Y⟩
  have hx := ch26SmoothHamiltonianField_eq w H
  have h := (ch26SmoothHamiltonianField_generates w H).2 p v
  rw [hx,hL.2.1 Y p] at h
  exact h.symm

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ E] [LieGroup 𝓘(ℝ,D) ∞ G] [IsManifold 𝓘(ℝ,E) ∞ M] in
private theorem orbitSmooth (ψ : SmoothAction D G E M) (p : M) :
    ContMDiff ID IE ∞ (fun g : G => ψ.action g p) :=
  ψ.smooth.comp (contMDiff_id.prodMk contMDiff_const)

omit [FiniteDimensional ℝ D] [LieGroup 𝓘(ℝ,D) ∞ G] in
private theorem adjointCLM_one_eval (Y : D) :
    adjointCLM (D := D) (1 : G) Y = Y := by
  have hf : (fun z : G => 1 * z * (1 : G)⁻¹) = id := by funext z; simp
  unfold adjointCLM
  rw [hf,mfderiv_id]
  rfl

private def orbitPair (ψ : SmoothAction D G E M) (L : D →ₗ[ℝ] (M → ℝ))
    (p : M) (Y : D) (g : G) : ℝ :=
  comomentDual L (ψ.action g p) (adjointCLM (D := D) g Y)

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
private theorem orbitPair_smooth (ψ : SmoothAction D G E M) (L : D →ₗ[ℝ] (M → ℝ))
    (hL : ∀ Y, ContMDiff IE IR ∞ (L Y)) (p : M) (Y : D) :
    ContMDiff ID IR ∞ (orbitPair ψ L p Y) :=
  ((comomentDual_smooth L hL).comp (orbitSmooth ψ p)).clm_apply
    ((ContinuousLinearMap.apply ℝ D Y).contMDiff.comp connectionAdjointCLM_contMDiff)

/-- Infinitesimal equivariance of reconstruction at the actual identity. -/
theorem comomentDual_orbitPair_derivative_unit
    {ψ : SmoothAction D G E M} {w : SymplecticForm E M} {L : D →ₗ[ℝ] (M → ℝ)}
    (hL : IsComomentLift ψ w L) (p : M) (X Y : D) :
    mfderiv ID IR (orbitPair ψ L p Y) 1 X = 0 := by
  let μ := comomentDual L
  have hμ : ContMDiff IE IV ∞ μ := comomentDual_smooth L hL.1
  let γ := unitVelocityCurve (G := G) X
  let o : G → M := fun g => ψ.action g p
  let a : ℝ → D →L[ℝ] ℝ := μ ∘ o ∘ γ
  let b : ℝ → D := fun t => adjointCLM (D := D) (γ t) Y
  let dμ : E →L[ℝ] D →L[ℝ] ℝ := mfderiv IE IV μ p
  let u : E := ψ.fundamental X p
  let v : E := ψ.fundamental Y p
  have hγ0 : γ 0 = 1 := unitVelocityCurve_zero X
  have ho0 : o (γ 0) = p := by rw [hγ0]; exact ψ.one p
  have hγ : MDifferentiableAt IR ID γ 0 :=
    (unitVelocityCurve_smoothAt X).mdifferentiableAt (by simp)
  have ho : MDifferentiableAt ID IE o (γ 0) := (orbitSmooth ψ p).mdifferentiableAt (by simp)
  have hm : MDifferentiableAt IE IV μ ((o ∘ γ) 0) := hμ.mdifferentiableAt (by simp)
  have haDiff : DifferentiableAt ℝ a 0 := (hm.comp 0 (ho.comp 0 hγ)).differentiableAt
  have haDeriv : HasDerivAt a (dμ u) 0 := by
    have hmChain := mfderiv_comp 0 hm (ho.comp 0 hγ)
    rw [mfderiv_eq_fderiv,mfderiv_comp 0 ho hγ] at hmChain
    let k : ℝ →L[ℝ] D := mfderiv IR ID γ 0
    let l : D →L[ℝ] E := mfderiv ID IE o (γ 0)
    let m : E →L[ℝ] D →L[ℝ] ℝ := mfderiv IE IV μ (o (γ 0))
    change fderiv ℝ a 0 = m.comp (l.comp k) at hmChain
    have hl : l (k 1) = u := by
      have hk : k 1 = X := unitVelocityCurve_derivative X
      let L : G → D →L[ℝ] E := fun q => mfderiv ID IE o q
      have hl : l = L 1 := congrArg L hγ0
      rw [hk,hl]
      rfl
    have hmeq : m = dμ := congrArg (fun q => (show E →L[ℝ] D →L[ℝ] ℝ from mfderiv IE IV μ q)) ho0
    have hv := DFunLike.congr_fun hmChain (1 : ℝ)
    change fderiv ℝ a 0 1 = m (l (k 1)) at hv
    rw [hmeq,hl] at hv
    rw [← hv]
    exact haDiff.hasDerivAt
  have hb : HasDerivAt b (lieBracketAtUnit (G := G) X Y) 0 := by
    rw [← connectionAdjointDifferential_eq_lieBracketAtUnit (G := G)]
    exact connectionAdjoint_curve_eval_hasDerivAt X Y
  have ha0 : a 0 = μ p := congrArg μ ho0
  have hb0 : b 0 = Y := by
    change adjointCLM (D := D) (γ 0) Y = Y
    rw [hγ0]
    exact adjointCLM_one_eval (G := G) Y
  have hprod := (haDeriv.hasFDerivAt.clm_apply hb.hasFDerivAt).hasDerivAt
  have hprod' : HasDerivAt (fun t => a t (b t))
      (a 0 (lieBracketAtUnit (G := G) X Y) + (dμ u) (b 0)) 0 := by
    simpa only [add_apply,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply,ContinuousLinearMap.toSpanSingleton_apply,one_smul] using hprod
  rw [ha0,hb0] at hprod'
  have hdEval : (dμ u) Y = w.form.eval₂ p v u := by
    let ev : (D →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ Y
    have hd := mfderiv_comp p ev.differentiableAt.mdifferentiableAt
      (hμ.mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv,ev.fderiv] at hd
    have hval := DFunLike.congr_fun hd u
    change (mfderiv IE IR (fun q : M => μ q Y) p : E →L[ℝ] ℝ) u = (dμ u) Y at hval
    exact hval.symm.trans (comomentDual_hamiltonian hL Y p u)
  have hbr : μ p (lieBracketAtUnit (G := G) X Y) = w.form.eval₂ p u v := by
    change L (lieBracketAtUnit (G := G) X Y) p = w.form.eval₂ p u v
    rw [hL.2.2 X Y]
    unfold poissonBracket
    rw [hL.2.1 X p,hL.2.1 Y p]
  have hs : w.form.eval₂ p v u = -w.form.eval₂ p u v := by
    let W : E [⋀^Fin 2]→L[ℝ] ℝ := w.form p
    have h := W.toAlternatingMap.map_swap (v := ![u,v]) (i := (0 : Fin 2)) (j := (1 : Fin 2)) (by decide)
    have he : ![u,v] ∘ (Equiv.swap (0 : Fin 2) 1) = ![v,u] := by
      ext i; fin_cases i <;> simp
    rw [he] at h
    exact h
  rw [hbr,hdEval,hs,add_neg_cancel] at hprod'
  let H := orbitPair ψ L p Y
  have hH : MDifferentiableAt ID IR H (γ 0) :=
    (orbitPair_smooth ψ L hL.1 p Y).mdifferentiableAt (by simp)
  have hc := mfderiv_comp 0 hH hγ
  rw [mfderiv_eq_fderiv] at hc
  let d : G → D →L[ℝ] ℝ := fun g => mfderiv ID IR H g
  let k : ℝ →L[ℝ] D := mfderiv IR ID γ 0
  have hv := DFunLike.congr_fun hc (1 : ℝ)
  change fderiv ℝ (H ∘ γ) 0 1 = d (γ 0) (k 1) at hv
  rw [hγ0,show k 1 = X from unitVelocityCurve_derivative X] at hv
  change d 1 X = 0
  rw [← hv]
  change fderiv ℝ (fun t => a t (b t)) 0 1 = 0
  rw [hprod'.hasFDerivAt.fderiv]
  simp

#print axioms comomentDual_smooth
#print axioms comomentDual_hamiltonian
#print axioms comomentDual_orbitPair_derivative_unit

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
private theorem pair_mul (ψ : SmoothAction D G E M)
    (L : D →ₗ[ℝ] (M → ℝ)) (p : M) (Y : D) (a g : G) :
    orbitPair ψ L p Y (a*g) =
      orbitPair ψ L (ψ.action g p) (adjointCLM (D := D) g Y) a := by
  rw [orbitPair,orbitPair,ψ.mul]
  have h := Ch21Adjoint.adjointMap_mul (D := D) a g
  have hCLM : adjointCLM (D := D) (a*g) =
      (adjointCLM (D := D) a).comp (adjointCLM (D := D) g) := h
  rw [hCLM]
  rfl

private theorem orbitPair_derivative_zero
    {ψ : SmoothAction D G E M} {w : SymplecticForm E M} {L : D →ₗ[ℝ] (M → ℝ)}
    (hL : IsComomentLift ψ w L) (p : M) (Y : D) (g : G) :
    (mfderiv ID IR (orbitPair ψ L p Y) g : D →L[ℝ] ℝ) = 0 := by
  let H := orbitPair ψ L p Y
  let K := orbitPair ψ L (ψ.action g p) (adjointCLM (D := D) g Y)
  let R : G → G := fun a => a * g⁻¹
  have hr : R g = 1 := mul_inv_cancel g
  have he : H = K ∘ R := by
    funext a
    change orbitPair ψ L p Y a = orbitPair ψ L (ψ.action g p) (adjointCLM (D := D) g Y) (a*g⁻¹)
    rw [← pair_mul, mul_assoc,inv_mul_cancel,mul_one]
  have hdK : MDifferentiableAt ID IR K (R g) :=
    (orbitPair_smooth ψ L hL.1 _ _).mdifferentiableAt (by simp)
  have hsR : ContMDiff ID ID ∞ R := contMDiff_mul_right
  have hdR : MDifferentiableAt ID ID R g := hsR.mdifferentiableAt (by simp)
  have hd := mfderiv_comp g hdK hdR
  let dK : G → D →L[ℝ] ℝ := fun a => mfderiv ID IR K a
  have hdz : dK 1 = 0 := by
    ext X
    exact comomentDual_orbitPair_derivative_unit hL (ψ.action g p) X (adjointCLM (D := D) g Y)
  have hzero : dK (R g) = 0 := (congrArg dK hr).trans hdz
  change (mfderiv ID IR (K ∘ R) g : D →L[ℝ] ℝ) = (dK (R g)).comp (mfderiv ID ID R g) at hd
  change (mfderiv ID IR H g : D →L[ℝ] ℝ) = 0
  rw [he,hd,hzero,ContinuousLinearMap.zero_comp]
  rfl

/-- On a connected group the native dual reconstruction is genuinely equivariant. -/
theorem comomentDual_isMomentMap [ConnectedSpace G]
    {ψ : SmoothAction D G E M} {w : SymplecticForm E M} {L : D →ₗ[ℝ] (M → ℝ)}
    (hL : IsComomentLift ψ w L) : IsMomentMap ψ w (comomentDual L) := by
  refine ⟨comomentDual_smooth L hL.1, ?_, ?_⟩
  · intro Y p v
    let y : D := Y
    exact comomentDual_hamiltonian (D := D) hL y p v
  intro g p Y
  let y : D := Y
  let Z : D := adjointCLM (D := D) g⁻¹ y
  let H : SmoothHamiltonians D G := ⟨orbitPair ψ L p Z,orbitPair_smooth ψ L hL.1 p Z⟩
  have hloc := scalar_locallyConstant_of_zeroDifferential H (orbitPair_derivative_zero hL p Z)
  have he := hloc.apply_eq_of_preconnectedSpace g 1
  have hadj : adjointCLM (D := D) g Z = y := by
    have h := Ch21Adjoint.adjointMap_mul (D := D) g g⁻¹
    have hCLM : adjointCLM (D := D) (g*g⁻¹) =
        (adjointCLM (D := D) g).comp (adjointCLM (D := D) g⁻¹) := h
    rw [mul_inv_cancel] at hCLM
    exact (DFunLike.congr_fun hCLM y).symm.trans (adjointCLM_one_eval (G := G) y)
  change comomentDual L (ψ.action g p) (adjointCLM (D := D) g Z) =
    comomentDual L (ψ.action (1 : G) p) (adjointCLM (D := D) (1 : G) Z) at he
  rw [hadj,ψ.one,adjointCLM_one_eval] at he
  exact he

/-- The literal connected-group criterion from §26.1. -/
theorem comomentLiftIffHamiltonian [ConnectedSpace G] (ψ : SmoothAction D G E M)
    (w : SymplecticForm E M) : comomentLiftIffHamiltonianStatement ψ w := by
  intro hs
  constructor
  · rintro ⟨_,μ,hμ⟩
    exact ⟨momentComponents μ,momentComponents_isComoment hμ⟩
  · rintro ⟨L,hL⟩
    exact ⟨hs,comomentDual L,comomentDual_isMomentMap hL⟩

#print axioms comomentDual_isMomentMap
#print axioms comomentLiftIffHamiltonian
end CannasHarness.Smooth.Ch26Comoment
