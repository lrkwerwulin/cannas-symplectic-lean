import CannasHarness.Chapter11HoferNativeCayleyExactSelectedDepth

/-! Geometry of the same actual center sequence, before any
curve extraction. Finite radial depth gives its direct true
Cayley limit, whether on the seam or strictly left. Infinite
true scaled boundary distance gives escape from all fixed balls. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 19000000
set_option synthInstance.maxHeartbeats 1200000
noncomputable section
open Set Filter Function Metric Complex
open scoped Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferNativeBoundary
local notation "P" => CylinderModel

theorem actual_native_Cayley_selected_center_tends_from_direct_radial_depth
    {r : ℝ} (hr : 0<r) (b : ℕ→P) (ρ : ℕ→ℝ) (hρ : ∀ n,0<ρ n)
    (hρ₀ : Tendsto ρ atTop (𝓝 0)) (hDisk : ∀ n,b n∈nativeHoferRoundDisk r) (d : ℝ)
    (hDepth : Tendsto (fun n=>nativeCayleyCenterDepth r (ρ n) (b n)) atTop (𝓝 d)) :
    0≤d ∧ Tendsto (fun n=>nativeCayleyCenterEndFactor r (ρ n) (b n)) atTop (𝓝 1) ∧
      Tendsto (fun n=>nativeCayleyOriginalCenterPoint r (ρ n) (b n)) atTop (𝓝 (-d,0)) := by
  let h := fun n=>nativeCayleyCenterDepth r (ρ n) (b n)
  let k := fun n=>nativeCayleyCenterEndFactor r (ρ n) (b n)
  have hd : 0≤d := ge_of_tendsto' hDepth
    (fun n=>(native_Cayley_original_center_factors hr (hρ n) (b n) (hDisk n)).1.le)
  have hC : Tendsto (fun n=>nativeCayleyScale r (ρ n)) atTop (𝓝 0) := by
    simpa only [nativeCayleyScale,zero_div] using hρ₀.div_const (2*r)
  have hk : Tendsto k atTop (𝓝 1) := by
    simpa only [k,nativeCayleyCenterEndFactor,zero_mul,sub_zero] using
      (tendsto_const_nhds (x:=(1:ℝ))).sub (hC.mul hDepth)
  have hDiv := (hDepth.neg.div hk (one_ne_zero : (1:ℝ)≠0))
  rw [div_one] at hDiv
  exact ⟨hd,hk,hDiv.prodMk_nhds (tendsto_const_nhds (x:=(0:ℝ)))⟩

theorem native_hofer_actual_radial_center_common_strict_left_margin
    (p : P) (hp : p.1=0) (γ d : ℝ) (hd : 0<d) (hCap : max d |p.2|<γ)
    (z : ℕ→P) (hZ : Tendsto z atTop (𝓝 (-d,0))) :
    (-d,0)∈ball p γ∩nativeHoferCROpenLeft ∧
      ∃ ε>0,∀ᶠ n in atTop,z n∈closedBall p (γ-ε) ∧ (z n).1≤ -ε := by
  let x : P := (-d,0)
  have hdist : dist x p=max d |p.2| := by
    rw [dist_eq_norm]
    change max |(-d)-p.1| |(0:ℝ)-p.2|=_
    rw [hp,sub_zero,zero_sub,abs_neg,abs_neg,abs_of_pos hd]
  have hx : x∈ball p γ∩nativeHoferCROpenLeft := ⟨by rw [mem_ball,hdist]; exact hCap,neg_neg_of_pos hd⟩
  let ε := min ((γ-dist x p)/2) (d/2)
  have hε : 0<ε := lt_min (half_pos (sub_pos.mpr hx.1)) (half_pos hd)
  refine ⟨hx,ε,hε,?_⟩
  filter_upwards [hZ.eventually (ball_mem_nhds x hε)] with n hn
  have hn' : dist (z n) x<ε := hn
  have hεD : ε≤(γ-dist x p)/2 := min_le_left _ _
  have hεd : ε≤d/2 := min_le_right _ _
  have hbound : dist (z n) p≤γ-ε := by
    have hTri := dist_triangle (z n) x p
    linarith
  have hAxis : |(z n).1+d|≤dist (z n) x := by
    rw [dist_eq_norm]
    change |(z n).1+d|≤max |(z n).1-(-d)| |(z n).2-0|
    rw [sub_neg_eq_add]
    exact le_max_left _ _
  exact ⟨hbound,by linarith [le_trans (le_abs_self ((z n).1+d)) hAxis]⟩

theorem native_hofer_actual_radial_center_strictly_outside_a_given_finite_window
    (p : P) (hp : p.1=0) (γ d : ℝ) (hd : 0≤d) (hCap : γ<max d |p.2|)
    (z : ℕ→P) (hz : Tendsto z atTop (𝓝 (-d,0))) :
    ∀ᶠ n in atTop,z n∉closedBall p γ := by
  let x : P := (-d,0)
  have hdist : dist x p=max d |p.2| := by
    rw [dist_eq_norm]
    change max |(-d)-p.1| |(0:ℝ)-p.2|=_
    rw [hp,sub_zero,zero_sub,abs_neg,abs_neg,abs_of_nonneg hd]
  have hNot : x∉closedBall p γ := by
    rw [mem_closedBall,hdist]
    exact hCap.not_ge
  exact hz.eventually ((isClosed_closedBall : IsClosed (closedBall p γ)).isOpen_compl.mem_nhds hNot)

theorem actual_native_Cayley_selected_center_escape_iff_true_scaled_dist
    {r : ℝ} (hr : 0<r) (b : ℕ→P) (ρ : ℕ→ℝ) (hρ : ∀ n,0<ρ n)
    (hDisk : ∀ n,b n∈nativeHoferRoundDisk r) :
    let z := fun n=>nativeCayleyOriginalCenterPoint r (ρ n) (b n)
    Tendsto (fun n=>‖z n‖) atTop atTop ↔
      Tendsto (fun n=>nativeRoundBoundaryDist r (b n)/ρ n) atTop atTop := by
  let z := fun n=>nativeCayleyOriginalCenterPoint r (ρ n) (b n)
  let d := fun n=>nativeRoundBoundaryDist r (b n)/ρ n
  have hBounds (n : ℕ) : d n≤‖z n‖ ∧ ‖z n‖≤4*d n := by
    obtain ⟨_,_,_,_,_,h₁,h₂,h₃,h₄⟩ :=
      actual_native_Cayley_selected_center_factor_and_depth_exact hr (hρ n) (b n) (hDisk n)
    exact ⟨h₁.trans h₃,h₄.trans (by linarith)⟩
  constructor
  · intro h
    apply tendsto_atTop_mono _ (h.atTop_div_const (show (0:ℝ)<4 by norm_num))
    intro n
    exact (div_le_iff₀ (show (0:ℝ)<4 by norm_num)).mpr (by simpa [mul_comm] using (hBounds n).2)
  · intro h
    exact tendsto_atTop_mono (fun n=>(hBounds n).1) h

theorem native_hofer_actual_Cayley_escaping_centers_leave_all_fixed_windows
    (z : ℕ→P) (hz : Tendsto (fun n=>‖z n‖) atTop atTop) :
    ∀ p : P,∀ R : ℝ,∀ᶠ n in atTop,z n∉closedBall p R := by
  intro p R
  filter_upwards [hz.eventually (eventually_gt_atTop (R+‖p‖))] with n hn hb
  have hT := norm_sub_le (z n-p) (-p)
  rw [sub_neg_eq_add,sub_add_cancel,norm_neg,←dist_eq_norm] at hT
  have hb' : dist (z n) p≤R := hb
  linarith

theorem NativeHoferUnweightedDiskSelection.actual_Cayley_finite_or_escape_on_given_indices
    {r : ℝ} {g : ℕ→P→ℝ} (S : NativeHoferUnweightedDiskSelection r g) (hr : 0<r)
    (σ : ℕ→ℕ) (hσ : StrictMono σ) :
    let Z := fun n=>nativeCayleyOriginalCenterPoint r (S.scale (σ n)) (S.center (σ n))
    (Tendsto (fun n=>S.scaledDistance (σ n)) atTop atTop ∧
      ∀ p : P,∀ R : ℝ,∀ᶠ n in atTop,Z n∉closedBall p R) ∨
    ∃ (τ : ℕ→ℕ) (d : ℝ),StrictMono τ ∧ StrictMono (fun n=>σ (τ n)+S.tail) ∧ 0≤d ∧
      Tendsto (fun n=>nativeCayleyCenterDepth r (S.scale (σ (τ n))) (S.center (σ (τ n))))
        atTop (𝓝 d) ∧ Tendsto (Z∘τ) atTop (𝓝 (-d,0)) ∧
      ((d=0 ∧ ((-d,0):P)∈{x : P|x.1=0}) ∨ (0<d ∧ ((-d,0):P)∈nativeHoferCROpenLeft)) := by
  let Z := fun n=>nativeCayleyOriginalCenterPoint r (S.scale (σ n)) (S.center (σ n))
  let e := fun n=>S.scaledDistance (σ n)
  let h := fun n=>nativeCayleyCenterDepth r (S.scale (σ n)) (S.center (σ n))
  by_cases he : Tendsto e atTop atTop
  · have hZ := (actual_native_Cayley_selected_center_escape_iff_true_scaled_dist hr
      (S.center∘σ) (S.scale∘σ) (fun n=>S.scale_pos (σ n)) (fun n=>S.center_inside (σ n))).mpr he
    exact Or.inl ⟨he,native_hofer_actual_Cayley_escaping_centers_leave_all_fixed_windows Z hZ⟩
  · rw [Filter.tendsto_atTop] at he
    push Not at he
    obtain ⟨B,hB⟩ := he
    have hNear : ∃ᶠ n : ℕ in atTop,e n≤B := hB.mono (fun _ hn=>hn.le)
    obtain ⟨t,ht,htB⟩ := extraction_of_frequently_atTop hNear
    have hI (n : ℕ) : h (t n)∈Icc (0:ℝ) (2*B) := by
      let j := σ (t n)
      have h₁ := (native_Cayley_original_center_factors hr (S.scale_pos j) (S.center j) (S.center_inside j)).1
      have h₂ := (actual_native_Cayley_selected_center_factor_and_depth_exact
        hr (S.scale_pos j) (S.center j) (S.center_inside j)).2.2.2.2.2.2.1
      exact ⟨h₁.le,h₂.trans (mul_le_mul_of_nonneg_left (htB n) (by norm_num))⟩
    obtain ⟨d,hd,u,hu,hD⟩ := isCompact_Icc.tendsto_subseq hI
    let τ := t∘u
    have hτ : StrictMono τ := ht.comp hu
    have hdt : Tendsto
        (fun n=>nativeCayleyCenterDepth r (S.scale (σ (τ n))) (S.center (σ (τ n)))) atTop (𝓝 d) := hD
    have hρ' : Tendsto (S.scale∘(σ∘τ)) atTop (𝓝 0) :=
      S.scale_zero.comp (hσ.comp hτ).tendsto_atTop
    obtain ⟨hd₀,_,hZ⟩ := actual_native_Cayley_selected_center_tends_from_direct_radial_depth hr
      (S.center∘(σ∘τ)) (S.scale∘(σ∘τ)) (fun n=>S.scale_pos (σ (τ n))) hρ'
      (fun n=>S.center_inside (σ (τ n))) d hdt
    refine Or.inr ⟨τ,d,hτ,fun _ _ h=>Nat.add_lt_add_right (hσ (hτ h)) _,hd₀,hdt,hZ,?_⟩
    rcases eq_or_lt_of_le hd.1 with hd0|hdP
    · exact Or.inl ⟨hd0.symm,by change -d=0; rw [←hd0,neg_zero]⟩
    · exact Or.inr ⟨hdP,neg_neg_of_pos hdP⟩

#print axioms actual_native_Cayley_selected_center_tends_from_direct_radial_depth
#print axioms native_hofer_actual_radial_center_common_strict_left_margin
#print axioms native_hofer_actual_radial_center_strictly_outside_a_given_finite_window
#print axioms actual_native_Cayley_selected_center_escape_iff_true_scaled_dist
#print axioms NativeHoferUnweightedDiskSelection.actual_Cayley_finite_or_escape_on_given_indices
end CannasHarness.Smooth.Ch11HoferNativeBubble
