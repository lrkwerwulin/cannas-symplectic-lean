import CannasHarness.Chapter11HoferNativeRoundDeficit
import Mathlib.Topology.UniformSpace.CompactConvergence

/-! Uniform convergence of the actual scaled quadratic defining
functions on compact sets, and stable inclusion of strict interior
and strict exterior compact sets. This is geometry, not compactness
of any pseudoholomorphic curve. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6400000
noncomputable section
open Set Filter Metric Function
open scoped Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeDisk
local notation "P" => CylinderModel

def nativeRoundLimitHalfPlane (b : P) (ℓ : ℝ) : Set P :=
  {z|nativeRoundNormalEval b z<ℓ}

def nativeRoundLimitExterior (b : P) (ℓ : ℝ) : Set P :=
  {z|ℓ<nativeRoundNormalEval b z}

def nativeRoundLimitLine (b : P) (ℓ : ℝ) : Set P :=
  {z|nativeRoundNormalEval b z=ℓ}

theorem native_round_normal_eval_continuous (b : P) : Continuous (nativeRoundNormalEval b) :=
  (continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd)

theorem native_round_margin_continuous (b : P) (ρ ℓ : ℝ) :
    Continuous (nativeRoundAffineMargin b ρ ℓ) :=
  ((native_round_normal_eval_continuous b).add
    (continuous_const.mul native_hofer_radius_sq_continuous)).sub continuous_const

theorem native_round_normal_eval_add_smul (b z : P) (t : ℝ) :
    nativeRoundNormalEval b (z+t • b)=nativeRoundNormalEval b z+t*nativeHoferRadiusSq b := by
  change b.1*(z.1+t*b.1)+b.2*(z.2+t*b.2)=b.1*z.1+b.2*z.2+t*(b.1^2+b.2^2)
  ring

theorem native_round_normal_eval_frontier {b : P} (hb : 0<nativeHoferRadiusSq b) (ℓ : ℝ) :
    frontier (nativeRoundLimitHalfPlane b ℓ)=nativeRoundLimitLine b ℓ := by
  let U := nativeRoundLimitHalfPlane b ℓ
  have hO : IsOpen U := isOpen_lt (native_round_normal_eval_continuous b) continuous_const
  have hK : IsClosed {z | nativeRoundNormalEval b z≤ℓ} :=
    isClosed_le (native_round_normal_eval_continuous b) continuous_const
  have hCl : closure U⊆{z | nativeRoundNormalEval b z≤ℓ} :=
    closure_minimal (fun z hz=>(show nativeRoundNormalEval b z<ℓ from hz).le) hK
  change frontier U=nativeRoundLimitLine b ℓ
  rw [frontier,hO.interior_eq]
  ext z
  constructor
  · intro hz
    exact (hCl hz.1).antisymm (le_of_not_gt hz.2)
  · intro hz
    have heq : nativeRoundNormalEval b z=ℓ := hz
    refine ⟨?_,fun h=>((show nativeRoundNormalEval b z<ℓ from h).ne heq)⟩
    let φ : ℝ→P := fun t=>z+(-t) • b
    have hf : Continuous φ := continuous_const.add (continuous_id.neg.smul continuous_const)
    have hIm : φ '' Ioo (0:ℝ) 1⊆U := by
      rintro _ ⟨t,ht,rfl⟩
      change nativeRoundNormalEval b (z+(-t) • b)<ℓ
      rw [native_round_normal_eval_add_smul,heq]
      have hP := mul_pos ht.1 hb
      linarith
    have h0 : (0:ℝ)∈closure (Ioo (0:ℝ) 1) := by
      rw [closure_Ioo zero_ne_one]
      exact left_mem_Icc.mpr zero_le_one
    have hz0 : z∈φ '' closure (Ioo (0:ℝ) 1) := ⟨0,h0,by simp [φ]⟩
    exact closure_mono hIm (image_closure_subset_closure_image hf hz0)

theorem native_round_margin_tendsto_uniform_on_compact
    {b : ℕ→P} {ρ ℓ : ℕ→ℝ} {p : P} {d : ℝ}
    (hb : Tendsto b atTop (𝓝 p)) (hρ : Tendsto ρ atTop (𝓝 0))
    (hℓ : Tendsto ℓ atTop (𝓝 d)) (K : Set P) (hK : IsCompact K) :
    TendstoUniformlyOn (fun n=>nativeRoundAffineMargin (b n) (ρ n) (ℓ n))
      (fun z=>nativeRoundNormalEval p z-d) atTop K := by
  let F : (P×ℝ×ℝ)→C(P,ℝ) := fun x=>⟨nativeRoundAffineMargin x.1 x.2.1 x.2.2,
    native_round_margin_continuous x.1 x.2.1 x.2.2⟩
  have hF : Continuous F := by
    apply ContinuousMap.continuous_of_continuous_uncurry F
    change Continuous (fun t : (P×ℝ×ℝ)×P=>t.1.1.1*t.2.1+t.1.1.2*t.2.2+
      (t.1.2.1/2)*nativeHoferRadiusSq t.2-t.1.2.2)
    exact (((continuous_fst.fst.fst.mul continuous_snd.fst).add
      (continuous_fst.fst.snd.mul continuous_snd.snd)).add
      ((continuous_fst.snd.fst.div_const 2).mul (native_hofer_radius_sq_continuous.comp continuous_snd))).sub
      continuous_fst.snd.snd
  have hFU : Tendsto (fun n=>F (b n,ρ n,ℓ n)) atTop (𝓝 (F (p,0,d))) :=
    hF.continuousAt.tendsto.comp (hb.prodMk_nhds (hρ.prodMk_nhds hℓ))
  have h := (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp hFU) K hK
  have h0 : TendstoUniformlyOn (fun n=>nativeRoundAffineMargin (b n) (ρ n) (ℓ n))
      (nativeRoundAffineMargin p 0 d) atTop K := h
  have heq : nativeRoundAffineMargin p 0 d=fun z=>nativeRoundNormalEval p z-d := by
    funext z
    simp only [nativeRoundAffineMargin,zero_div,zero_mul,add_zero]
  rwa [heq] at h0

private theorem native_round_uniform_neg
    {f : ℕ→P→ℝ} {g : P→ℝ} {K : Set P} (hK : IsCompact K) (hg : Continuous g)
    (hInside : ∀ z∈K,g z<0) (hU : TendstoUniformlyOn f g atTop K) :
    ∀ᶠ n : ℕ in atTop,∀ z∈K,f n z<0 := by
  by_cases hN : K.Nonempty
  · obtain ⟨p,hp,hMax⟩ := hK.exists_isMaxOn hN hg.continuousOn
    have hε := neg_pos.mpr (hInside p hp)
    refine ((Metric.tendstoUniformlyOn_iff.mp hU) (-g p) hε).mono (fun n hn z hz=>?_ )
    have hDist := hn z hz
    rw [Real.dist_eq] at hDist
    have hLe : g z≤g p := hMax hz
    linarith [(abs_lt.mp hDist).1]
  · exact Eventually.of_forall (fun _ z hz=>(hN ⟨z,hz⟩).elim)

private theorem native_round_uniform_pos
    {f : ℕ→P→ℝ} {g : P→ℝ} {K : Set P} (hK : IsCompact K) (hg : Continuous g)
    (hOutside : ∀ z∈K,0<g z) (hU : TendstoUniformlyOn f g atTop K) :
    ∀ᶠ n : ℕ in atTop,∀ z∈K,0<f n z := by
  by_cases hN : K.Nonempty
  · obtain ⟨p,hp,hMin⟩ := hK.exists_isMinOn hN hg.continuousOn
    refine ((Metric.tendstoUniformlyOn_iff.mp hU) (g p) (hOutside p hp)).mono (fun n hn z hz=>?_ )
    have hDist := hn z hz
    rw [Real.dist_eq] at hDist
    have hLe : g p≤g z := hMin hz
    linarith [(abs_lt.mp hDist).2]
  · exact Eventually.of_forall (fun _ z hz=>(hN ⟨z,hz⟩).elim)

theorem native_round_rescaled_compact_strict_interior
    {r : ℝ} {b : ℕ→P} {ρ : ℕ→ℝ} {p : P} {d : ℝ}
    (hρ₀ : ∀ n,0<ρ n) (hb : Tendsto b atTop (𝓝 p)) (hρ : Tendsto ρ atTop (𝓝 0))
    (hℓ : Tendsto (fun n=>nativeRoundBoundaryOffset r (ρ n) (b n)) atTop (𝓝 d))
    {W : Set P} (hW : IsCompact W) (hInside : W⊆nativeRoundLimitHalfPlane p d) :
    ∀ᶠ n : ℕ in atTop,W⊆nativeBubbleAffine (b n) (ρ n) ⁻¹' nativeHoferRoundDisk r := by
  have hU := native_round_margin_tendsto_uniform_on_compact hb hρ hℓ W hW
  exact (native_round_uniform_neg hW ((native_round_normal_eval_continuous p).sub continuous_const)
    (fun z hz=>sub_neg.mpr (hInside hz)) hU).mono fun n hn z hz=>
      (native_round_rescaled_mem_iff_margin_neg (hρ₀ n) (b n) z).mpr (hn z hz)

theorem native_round_rescaled_compact_strict_exterior
    {r : ℝ} {b : ℕ→P} {ρ : ℕ→ℝ} {p : P} {d : ℝ}
    (hρ₀ : ∀ n,0<ρ n) (hb : Tendsto b atTop (𝓝 p)) (hρ : Tendsto ρ atTop (𝓝 0))
    (hℓ : Tendsto (fun n=>nativeRoundBoundaryOffset r (ρ n) (b n)) atTop (𝓝 d))
    {W : Set P} (hW : IsCompact W) (hOutside : W⊆nativeRoundLimitExterior p d) :
    ∀ᶠ n : ℕ in atTop,W⊆(nativeBubbleAffine (b n) (ρ n) ⁻¹' nativeHoferRoundClosedDisk r)ᶜ := by
  have hU := native_round_margin_tendsto_uniform_on_compact hb hρ hℓ W hW
  refine (native_round_uniform_pos hW ((native_round_normal_eval_continuous p).sub continuous_const)
    (fun z hz=>sub_pos.mpr (hOutside hz)) hU).mono (fun n hn z hz=>?_ )
  have hPos := mul_pos (mul_pos (by norm_num : (0:ℝ)<2) (hρ₀ n)) (hn z hz)
  rw [←native_round_scaled_defining_error (hρ₀ n) (b n) z] at hPos
  exact not_le.mpr (sub_pos.mp hPos)

#print axioms native_round_normal_eval_frontier
#print axioms native_round_margin_tendsto_uniform_on_compact
#print axioms native_round_rescaled_compact_strict_interior
#print axioms native_round_rescaled_compact_strict_exterior
end CannasHarness.Smooth.Ch11HoferNativeBubble
