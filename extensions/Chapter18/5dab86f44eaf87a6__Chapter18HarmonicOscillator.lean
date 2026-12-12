import CannasHarness.CodexAIGCHamiltonian
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option warningAsError true
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch18OscillatorComplete

abbrev Plane := ℝ × ℝ

def planeTensor : Plane [⋀^Fin 2]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.alternatizeUncurryFin
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight
      (ContinuousAlternatingMap.ofSubsingleton ℝ Plane ℝ (0 : Fin 1)
        (ContinuousLinearMap.snd ℝ ℝ ℝ)))

theorem planeTensor_pair (u v : Plane) :
    planeTensor ![u,v] = u.1 * v.2 - v.1 * u.2 := by
  unfold planeTensor
  rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply,Fin.sum_univ_two]
  have h0 : Fin.removeNth (0 : Fin 2) ![u,v] = ![v] := by funext i; fin_cases i; rfl
  have h1 : Fin.removeNth (1 : Fin 2) ![u,v] = ![u] := by funext i; fin_cases i; rfl
  rw [h0,h1]
  change (1 : ℤ) • (u.1 * v.2) + (-1 : ℤ) • (v.1 * u.2) = _
  simp [sub_eq_add_neg]

def planeTwoForm : Form Plane Plane 2 := fun _ => planeTensor

theorem inChart_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} (A : Form E E k) (p : E) : A.inChart p = fun x => A x := by
  funext x
  simp only [Form.inChart,Form.pullback,chartAt_self_eq,OpenPartialHomeomorph.refl_symm]
  change (A x).compContinuousLinearMap (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (id : E → E) x) = A x
  rw [mfderiv_id]
  rfl

theorem planeTwoForm_symplectic : planeTwoForm.IsSymplectic := by
  refine ⟨?_,?_,?_⟩
  · intro p
    rw [inChart_self]
    exact contDiff_const.contDiffOn
  · intro p y hy
    rw [inChart_self]
    simp only [planeTwoForm,extDerivWithin,fderivWithin_const_apply]
    exact (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ Plane ℝ).map_zero
  · intro p u hu
    have hq := hu (0,1)
    have hp := hu (1,0)
    change planeTensor ![u,(0,1)] = 0 at hq
    change planeTensor ![u,(1,0)] = 0 at hp
    rw [planeTensor_pair] at hq hp
    apply Prod.ext
    · change u.1 = 0
      simpa using hq
    · change u.2 = 0
      simpa using hp

def planeSymplectic : SymplecticForm Plane Plane :=
  ⟨planeTwoForm,planeTwoForm_symplectic⟩

def oscillatorEnergy (mass k : ℝ) (qp : Plane) : ℝ :=
  qp.2 ^ 2 / (2 * mass) + k * qp.1 ^ 2 / 2

theorem oscillatorEnergy_smooth (mass k : ℝ) :
    ContMDiff 𝓘(ℝ,Plane) 𝓘(ℝ,ℝ) ∞ (oscillatorEnergy mass k) := by
  apply ContDiff.contMDiff
  change ContDiff ℝ ∞ (fun qp : Plane => qp.2 ^ 2 / (2 * mass) + k * qp.1 ^ 2 / 2)
  exact ((contDiff_id.snd.pow 2).div_const (2 * mass)).add
    ((contDiff_const.mul (contDiff_id.fst.pow 2)).div_const 2)

def energyDerivative (mass k : ℝ) (qp : Plane) : Plane →L[ℝ] ℝ :=
  (k * qp.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
    (qp.2 / mass) • ContinuousLinearMap.snd ℝ ℝ ℝ

theorem energy_hasFDerivAt (mass k : ℝ) (hm : mass ≠ 0) (qp : Plane) :
    HasFDerivAt (oscillatorEnergy mass k) (energyDerivative mass k qp) qp := by
  have hq := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := qp)
  have hp := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := qp)
  have h := ((hp.pow 2).mul_const ((2 * mass)⁻¹)).add
    (((hasFDerivAt_const k qp).mul (hq.pow 2)).mul_const ((2 : ℝ)⁻¹))
  change HasFDerivAt (oscillatorEnergy mass k) _ qp at h
  apply h.congr_fderiv
  apply ContinuousLinearMap.ext
  intro v
  simp [energyDerivative]
  field_simp
  ring

theorem energyDerivative_eq_zero_iff (mass k : ℝ) (hm : mass ≠ 0) (hk : k ≠ 0)
    (qp : Plane) : energyDerivative mass k qp = 0 ↔ qp = 0 := by
  constructor
  · intro h
    have hq := congrArg (fun L : Plane →L[ℝ] ℝ => L (1,0)) h
    have hp := congrArg (fun L : Plane →L[ℝ] ℝ => L (0,1)) h
    have hq0 : qp.1 = 0 := by
      simpa [energyDerivative,hk] using hq
    have hp0 : qp.2 = 0 := by
      simpa [energyDerivative,hm] using hp
    exact Prod.ext hq0 hp0
  · rintro rfl
    simp [energyDerivative]

theorem energy_mfderiv (mass k : ℝ) (hm : mass ≠ 0) (qp : Plane) :
    mfderiv 𝓘(ℝ,Plane) 𝓘(ℝ,ℝ) (oscillatorEnergy mass k) qp =
      energyDerivative mass k qp := by
  rw [mfderiv_eq_fderiv]
  exact (energy_hasFDerivAt mass k hm qp).fderiv

def oscillatorSystem (mass k : ℝ) : HamiltonianSystem Plane Plane :=
  ⟨planeSymplectic,oscillatorEnergy mass k,oscillatorEnergy_smooth mass k⟩

theorem oscillator_poisson_self (mass k : ℝ) :
    poissonBracket planeSymplectic (oscillatorEnergy mass k) (oscillatorEnergy mass k) = 0 := by
  funext p
  change planeTensor ![_,_] = 0
  rw [planeTensor_pair]
  ring

/-- The actual differential is independent on precisely the complement
of the equilibrium. Neither the nonfixed condition nor its density is assumed. -/
theorem oscillator_differential_nonzero (mass k : ℝ) (hm : mass ≠ 0) (hk : k ≠ 0)
    (qp : Plane) (hqp : qp ≠ 0) :
    (mfderiv 𝓘(ℝ,Plane) 𝓘(ℝ,ℝ) (oscillatorEnergy mass k) qp).toLinearMap ≠ 0 := by
  intro h
  apply hqp
  apply (energyDerivative_eq_zero_iff mass k hm hk qp).mp
  rw [← energy_mfderiv mass k hm]
  apply ContinuousLinearMap.ext
  intro v
  exact LinearMap.congr_fun h v

theorem oscillator_completelyIntegrable (mass k : ℝ) (hm : 0 < mass) (hk : 0 < k) :
    (oscillatorSystem mass k).IsCompletelyIntegrable := by
  refine ⟨1,0,fun _ => oscillatorEnergy mass k,rfl,?_,rfl,
    fun _ => oscillatorEnergy_smooth mass k,fun _ => oscillator_poisson_self mass k,
    fun _ _ => oscillator_poisson_self mass k,{(0 : Plane)}ᶜ,
    isClosed_singleton.isOpen_compl,dense_compl_singleton (0 : Plane),?_⟩
  · simp [Plane,Module.finrank_prod]
  · intro qp hqp
    rw [linearIndependent_unique_iff]
    apply oscillator_differential_nonzero mass k (ne_of_gt hm) (ne_of_gt hk) qp
    simpa only [mem_compl_iff,mem_singleton_iff] using hqp

/-- Exactly the historical harmonic-oscillator statement, with the same
native plane, standard pairing and energy. No extra input hypothesis. -/
theorem original_harmonicOscillator_statement :
    ∀ mass k : ℝ, 0 < mass → 0 < k →
    ∃ S : HamiltonianSystem (ℝ × ℝ) (ℝ × ℝ),
      (∀ p u v, Form.eval₂ S.symplectic.form p u v =
        (show ℝ × ℝ from u).1 * (show ℝ × ℝ from v).2 -
          (show ℝ × ℝ from v).1 * (show ℝ × ℝ from u).2) ∧
      S.hamiltonian = oscillatorEnergy mass k ∧ S.IsCompletelyIntegrable := by
  intro mass k hm hk
  refine ⟨oscillatorSystem mass k,?_,rfl,oscillator_completelyIntegrable mass k hm hk⟩
  intro p u v
  exact planeTensor_pair u v

#print axioms oscillator_completelyIntegrable
#print axioms original_harmonicOscillator_statement
#print axioms energy_hasFDerivAt
#print axioms energyDerivative_eq_zero_iff
#print axioms energy_mfderiv
#print axioms planeTwoForm_symplectic
#print axioms oscillatorEnergy_smooth
end CannasHarness.Smooth.Ch18OscillatorComplete
