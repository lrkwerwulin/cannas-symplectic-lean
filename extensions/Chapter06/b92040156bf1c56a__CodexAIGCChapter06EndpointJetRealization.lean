import CannasHarness.CodexAIGCChapter06TimeJetSeries
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Parameter-dependent Borel realization of closed-time endpoint jets

For arbitrary compactly supported smooth functions of the spatial
parameter, each prescribed pure time derivative is obtained along the
whole time-zero hyperplane by one genuine jointly smooth function.
No analyticity, uniform support across all derivative orders, growth
bounds on the jets, or open-time extension hypothesis is assumed.
-/

set_option autoImplicit false

noncomputable section

open Filter Set Topology
open scoped ContDiff BigOperators

namespace CannasHarness.Smooth.Ch06EndpointJetRealization

open Ch06TimeJetRescaling Ch06TimeJetSeries

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private def η (t : ℝ) : ℝ :=
  Real.smoothTransition (t+2) * Real.smoothTransition (2-t)

private theorem η_smooth : ContDiff ℝ ∞ η :=
  (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))

private theorem η_one {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) : η t = 1 := by
  have h₁ : 1 ≤ t+2 := by linarith only [ht.1]
  have h₂ : 1 ≤ 2-t := by linarith only [ht.2]
  simp only [η,Real.smoothTransition.one_of_one_le h₁,Real.smoothTransition.one_of_one_le h₂,
    one_mul]

private theorem η_zero {t : ℝ} (ht : t ∉ Icc (-2 : ℝ) 2) : η t = 0 := by
  by_cases h : t < -2
  · have hz : t+2 ≤ 0 := by linarith only [h]
    simp only [η,Real.smoothTransition.zero_of_nonpos hz,zero_mul]
  · have h' : 2 < t := lt_of_not_ge (fun h' => ht ⟨le_of_not_gt h,h'⟩)
    have hz : 2-t ≤ 0 := by linarith only [h']
    simp only [η,Real.smoothTransition.zero_of_nonpos hz,mul_zero]

/-- One genuine cutoff Taylor monomial, with nonconstant spatial coefficient. -/
def timeJetTerm (n : ℕ) (j : E → F) (z : ℝ × E) : F :=
  (η z.1 * (z.1 ^ n / (n.factorial : ℝ))) • j z.2

private theorem timeJetTerm_smooth (n : ℕ) (j : E → F) (hj : ContDiff ℝ ∞ j) :
    ContDiff ℝ ∞ (timeJetTerm n j) :=
  (((η_smooth.comp contDiff_fst).mul
    ((contDiff_fst.pow n).div_const _)).smul (hj.comp contDiff_snd))

omit [NormedSpace ℝ E] in
private theorem timeJetTerm_compact (n : ℕ) {j : E → F} (hj : HasCompactSupport j) :
    HasCompactSupport (timeJetTerm n j) := by
  apply HasCompactSupport.intro (isCompact_Icc.prod hj)
  intro z hz
  by_cases ht : z.1 ∈ Icc (-2 : ℝ) 2
  · have hx : z.2 ∉ tsupport j := fun h => hz ⟨ht,h⟩
    have hjz : j z.2 = 0 := by
      by_contra hn
      exact hx (subset_tsupport j hn)
    simp only [timeJetTerm,hjz,smul_zero]
  · simp only [timeJetTerm,η_zero ht,zero_mul,zero_smul]

/-- Rescaling does not change the normal n-th Taylor coefficient, because
the time argument gains exactly the inverse factor used for the amplitude. -/
theorem scaled_timeJetTerm_slice_deriv (n k : ℕ) {μ : ℝ} (hμ : 1 ≤ μ)
    (j : E → F) (x : E) :
    iteratedDeriv k (fun t : ℝ => scaledTimeTerm n μ (timeJetTerm n j) (t,x)) 0 =
      if k = n then j x else 0 := by
  have hμn : μ ^ n ≠ 0 := pow_ne_zero n (ne_of_gt (zero_lt_one.trans_le hμ))
  have hi : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := ⟨by norm_num,by norm_num⟩
  have hc : Tendsto (fun t : ℝ => μ*t) (𝓝 0) (𝓝 0) := by
    have hc' : Continuous (fun t : ℝ => μ*t) := continuous_const.mul continuous_id
    simpa only [mul_zero] using hc'.tendsto (0:ℝ)
  have hn : ∀ᶠ t : ℝ in 𝓝 0, μ*t ∈ Ioo (-1 : ℝ) 1 :=
    hc.eventually (isOpen_Ioo.mem_nhds hi)
  have he :
      (fun t : ℝ => scaledTimeTerm n μ (timeJetTerm n j) (t,x)) =ᶠ[𝓝 0]
      fun t : ℝ => (t ^ n / (n.factorial : ℝ)) • j x := by
    filter_upwards [hn] with t h
    change (μ ^ n)⁻¹ • ((η (μ*t) * ((μ*t)^n / (n.factorial : ℝ))) • j x) =
      (t ^ n / (n.factorial : ℝ)) • j x
    rw [η_one h,one_mul,mul_pow,smul_smul]
    congr 1
    rw [← mul_div_assoc,← mul_assoc,inv_mul_cancel₀ hμn,one_mul]
  rw [he.iteratedDeriv_eq k]
  have hpoly : ContDiffAt ℝ k (fun t : ℝ => t^n / (n.factorial:ℝ)) 0 :=
    ((contDiff_id.pow n).div_const _).contDiffAt
  rw [iteratedDeriv_smul_const hpoly,iteratedDeriv_div_const,iteratedDeriv_fun_pow_zero]
  by_cases h : k = n
  · rw [if_pos h,if_pos h,div_self (by exact_mod_cast Nat.factorial_ne_zero n),one_smul]
  · rw [if_neg h,if_neg h,Nat.cast_zero,zero_div,zero_smul]

/-- The real slice derivative is precisely the full derivative evaluated
on copies of the genuine time tangent vector. -/
theorem slice_iteratedDeriv_eq_joint (f : ℝ × E → F) (hf : ContDiff ℝ ∞ f)
    (k : ℕ) (t : ℝ) (y : E) :
    iteratedDeriv k (fun s : ℝ => f (s,y)) t =
      iteratedFDeriv ℝ k f (t,y) (fun _ => (1,0)) := by
  let C : ℝ →L[ℝ] (ℝ × E) := ContinuousLinearMap.inl ℝ ℝ E
  let a : ℝ × E := (0,y)
  let g : ℝ × E → F := fun z => f (z+a)
  have hg : ContDiff ℝ ∞ g := hf.comp (contDiff_id.add contDiff_const)
  have hcomp : (fun s : ℝ => f (s,y)) = g ∘ C := by
    funext s
    change f (s,y) = f ((s,0)+a)
    congr 1
    ext <;> simp [a]
  rw [hcomp,iteratedDeriv_eq_iteratedFDeriv,
    C.iteratedFDeriv_comp_right hg t (WithTop.coe_le_coe.mpr le_top)]
  change iteratedFDeriv ℝ k (fun z : ℝ × E => f (z+a)) (t,0) (fun _ => (1,0)) = _
  rw [iteratedFDeriv_comp_add_right]
  simp [a]

private def evalJet (k : ℕ) (v : Fin k → ℝ × E) :
    ((ℝ × E) [×k]→L[ℝ] F) →L[ℝ] F :=
  ({ toFun := fun D => D v
     map_add' := fun D D' => by simp only [ContinuousMultilinearMap.add_apply]
     map_smul' := fun c D => by simp only [ContinuousMultilinearMap.smul_apply,RingHom.id_apply] } :
    ((ℝ × E) [×k]→L[ℝ] F) →ₗ[ℝ] F).mkContinuous (∏ i, ‖v i‖)
      (fun D => by
        change ‖D v‖ ≤ _
        simpa only [mul_comm] using D.le_opNorm v)

/-- Borel realization along the entire time-zero slice, with all true
derivatives and the original non-flattened time parameter. -/
theorem exists_smooth_with_prescribed_time_jets [CompleteSpace F]
    (j : ℕ → E → F) (hj : ∀ n, ContDiff ℝ ∞ (j n)) (hc : ∀ n, HasCompactSupport (j n)) :
    ∃ f : ℝ × E → F, ContDiff ℝ ∞ f ∧
      (∀ n x, iteratedDeriv n (fun t : ℝ => f (t,x)) 0 = j n x) ∧
      ∀ z : ℝ × E, (∀ n, j n z.2 = 0) → f z = 0 := by
  classical
  let g₀ : ℕ → ℝ × E → F := fun n => timeJetTerm n (j n)
  have hg₀ : ∀ n, ContDiff ℝ ∞ (g₀ n) := fun n => timeJetTerm_smooth n (j n) (hj n)
  obtain ⟨μ,hμ,hF,hSeries⟩ := exists_smooth_rescaled_series g₀ hg₀ (fun n => timeJetTerm_compact n (hc n))
  let g : ℕ → ℝ × E → F := fun n => scaledTimeTerm n (μ n) (g₀ n)
  let Fsum : ℝ × E → F := fun z => ∑' n, g n z
  have hg : ∀ n, ContDiff ℝ ∞ (g n) := fun n =>
    ((hg₀ n).comp (dilateTime (E := E) (μ n)).contDiff).const_smul _
  refine ⟨Fsum,hF,?_,?_⟩
  · intro k x
    let v : Fin k → ℝ × E := fun _ => (1,0)
    let L := evalJet (F := F) k v
    have hs := hSeries k (0,x)
    rw [slice_iteratedDeriv_eq_joint Fsum hF]
    change L (iteratedFDeriv ℝ k Fsum (0,x)) = j k x
    rw [hs.2,L.map_tsum hs.1]
    have heq (n : ℕ) : L (iteratedFDeriv ℝ k (g n) (0,x)) = if k = n then j n x else 0 := by
      change iteratedFDeriv ℝ k (g n) (0,x) (fun _ => (1,0)) = _
      rw [← slice_iteratedDeriv_eq_joint (g n) (hg n)]
      exact scaled_timeJetTerm_slice_deriv n k (hμ n) (j n) x
    change (∑' n, L (iteratedFDeriv ℝ k (g n) (0,x))) = _
    simp_rw [heq]
    exact tsum_eq_single k (fun n hn => if_neg (Ne.symm hn)) |>.trans (if_pos rfl)
  · intro z hz
    have h0 (n : ℕ) : g n z = 0 := by
      change (μ n ^ n)⁻¹ • ((η (μ n * z.1) * ((μ n * z.1)^n / (n.factorial:ℝ))) • j n z.2) = 0
      rw [hz n,smul_zero,smul_zero]
    simp only [Fsum,h0,tsum_zero]

end CannasHarness.Smooth.Ch06EndpointJetRealization
