import CannasHarness.Chapter28ActualMixedOrbitCenterSaturation

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section
open Set Function Filter Topology BigOperators
namespace CannasHarness.Chapter28ActualMixedSignedSupport
open CannasHarness.Chapter28ActualMixedOrbitCenterSaturation

variable {G J K V M : Type} [Fintype K] [TopologicalSpace G] [CompactSpace G]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace M] [T2Space M] [CompactSpace M]
variable (C : OpenPartialHomeomorph (SignedCell G J K) M)
variable (μ : M→(V→L[ℝ]ℝ)) (p:M) (b:G→M)
variable (hB : ∀g:G,C (actualCenterAxis (J:=J) (K:=K) g)=b g)
variable (hAxis : ∀g:G,actualCenterAxis (J:=J) (K:=K) g∈C.source)
variable (f : J→V) (u : (K→ℤ)→V) (γ : ℝ) (hγ : 0<γ)
variable (hInv : ∀g:G,μ (b g)=μ p)
variable (hFree : ∀ z∈C.source,∀j:J,μ (C z) (f j)-μ p (f j)=z.2.1 j)
variable (hWeight : ∀ z∈C.source,∀a:K→ℤ,
  μ (C z) (u a)-μ p (u a)=-(γ*∑ i:K,(a i:ℝ)*Complex.normSq (z.2.2 i)))

private theorem exists_small_positive (S:Set ℝ) (hS:S∈𝓝 0) :
    ∃ t:ℝ,0<t∧t<1∧t∈S := by
  obtain ⟨r,hr,hrS⟩ := Metric.mem_nhds_iff.mp hS
  let t := min (r/2) (1/2)
  have hp : 0<t := lt_min (by linarith) (by norm_num)
  have hs : t<r := (min_le_left _ _).trans_lt (by linarith)
  refine ⟨t,hp,(min_le_right _ _).trans_lt (by norm_num),hrS ?_⟩
  simpa only [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs,abs_of_pos hp] using hs

include hB hAxis hγ hInv hFree hWeight in
/-- From actual local mixed normal-form data, the literal global
support test for every original signed integer weight direction.
Forward: saturate the center, then use the true convex original
moment image to promote local support. Reverse: a genuine small
complex coordinate tests every negative signed rate. No Morse–Bott
separate scalar maximum result or supplied support condition. -/
theorem actualMixedChart_signedSupport_iff
    (g₀:G) (hp:b g₀=p)
    (hConn:IsPreconnected (μ ⁻¹' {μ p})) (hμ:Continuous μ) (hConv:Convex ℝ (range μ))
    (a:K→ℤ) :
    (∀q:M,μ q (u a)≤μ p (u a)) ↔ ∀k:K,0≤a k := by
  classical
  constructor
  · intro hTop k
    by_contra! hNeg
    let line (t:ℝ) : SignedCell G J K :=
      (g₀,0,fun j:K↦if j=k then (t:ℂ) else 0)
    have hLc : Continuous line := by
      apply continuous_const.prodMk
      apply continuous_const.prodMk
      apply continuous_pi
      intro j
      by_cases hj:j=k
      · simpa [line,hj] using Complex.continuous_ofReal
      · simpa [line,hj] using (continuous_const:Continuous (fun _:ℝ↦(0:ℂ)))
    have hL0 : line 0=actualCenterAxis g₀ := by
      simp [line,actualCenterAxis]
      rfl
    have hIn : line ⁻¹' C.source∈𝓝 (0:ℝ) :=
      hLc.continuousAt (C.open_source.mem_nhds (hL0.symm ▸ hAxis g₀))
    obtain ⟨t,ht,_ht1,htC⟩ := exists_small_positive (line ⁻¹' C.source) hIn
    have hSum : (∑ i:K,(a i:ℝ)*Complex.normSq ((line t).2.2 i))=(a k:ℝ)*(t*t) := by
      rw [Finset.sum_eq_single k]
      · simp [line,Complex.normSq_ofReal]
      · intro j _ hj; simp [line,hj]
      · simp
    have hval := hWeight (line t) htC a
    rw [hSum] at hval
    have hk : (a k:ℝ)<0 := by exact_mod_cast hNeg
    have hab : 0< -(γ*((a k:ℝ)*(t*t))) :=
      neg_pos.mpr (mul_neg_of_pos_of_neg hγ (mul_neg_of_neg_of_pos hk (mul_pos ht ht)))
    linarith only [hval,hab,hTop (C (line t))]
  · intro hPos q
    obtain ⟨S,hS,hS₀,hSat⟩ := actualMixedChart_saturatedMomentNeighborhood
      C μ p b hB hAxis f u γ hγ hInv hFree hWeight g₀ hp hConn hμ
    have hNear (x:V→L[ℝ]ℝ) (hx:x∈range μ) (hxS:x∈S) : x (u a)≤μ p (u a) := by
      obtain ⟨y,rfl⟩ := hx
      have hy : y∈C.target := hSat hxS
      let z := C.symm y
      have hz : z∈C.source := C.map_target hy
      have hEq : C z=y := C.right_inv hy
      have hval := hWeight z hz a
      rw [hEq] at hval
      have hsum : 0≤∑ i:K,(a i:ℝ)*Complex.normSq (z.2.2 i) := by
        apply Finset.sum_nonneg
        intro i _
        have h0 : 0≤(a i:ℝ) := by exact_mod_cast hPos i
        exact mul_nonneg h0 (Complex.normSq_nonneg _)
      have h := mul_nonneg hγ.le hsum
      linarith only [hval,h]
    let path (t:ℝ) : V→L[ℝ]ℝ := μ p+t•(μ q-μ p)
    have hc : Continuous path := continuous_const.add (continuous_id.smul continuous_const)
    have h0 : path 0∈S := by simpa [path] using hS₀
    obtain ⟨t,ht,ht1,htS⟩ := exists_small_positive (path ⁻¹' S)
      (hc.continuousAt (hS.mem_nhds h0))
    have hPath : path t=(1-t)•μ p+t•μ q := by
      apply ContinuousLinearMap.ext
      intro v
      change (μ p+t•(μ q-μ p)) v=((1-t)•μ p+t•μ q) v
      simp only [add_apply,sub_apply,smul_apply,smul_eq_mul]
      ring
    have hRange : path t∈range μ := by
      rw [hPath]
      exact hConv (mem_range_self p) (mem_range_self q) (sub_nonneg.mpr ht1.le) ht.le (by ring)
    have hl := hNear (path t) hRange htS
    change (μ p+t•(μ q-μ p)) (u a)≤μ p (u a) at hl
    simp only [add_apply,smul_apply,smul_eq_mul,sub_apply] at hl
    by_contra! hn
    have hp := mul_pos ht (sub_pos.mpr hn)
    linarith only [hl,hp]

end CannasHarness.Chapter28ActualMixedSignedSupport

