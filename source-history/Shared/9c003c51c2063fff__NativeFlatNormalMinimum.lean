import CannasHarness.NativeHessianMinimum
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

noncomputable section
open Set Filter Topology
open scoped ContDiff

namespace CannasHarness.NativeFlatNormalMinimum

variable {K N : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
  [NormedAddCommGroup N] [NormedSpace ℝ N]

abbrev Hessian (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  E →L[ℝ] E →L[ℝ] ℝ

/-- A symmetric nondegenerate semidefinite real form is definite.
If a diagonal value is zero, vary the corresponding direction in
every line and use positivity to contradict a nonzero mixed term. -/
theorem positive_of_nonnegative_nondegenerate (B : Hessian N)
    (hs : ∀ v w, B v w = B w v) (hpos : ∀ v, 0 ≤ B v v)
    (hnd : ∀ v, (∀ w, B v w = 0) → v = 0) :
    ∀ v, v ≠ 0 → 0 < B v v := by
  intro v hv
  by_contra! h
  have hvv : B v v = 0 := le_antisymm h (hpos v)
  apply hv (hnd v ?_)
  intro w
  by_contra hneq
  let t := -(B w w + 1) / (2 * B v w)
  have he : t * (2 * B v w) = -(B w w + 1) :=
    div_mul_cancel₀ _ (mul_ne_zero (by norm_num) hneq)
  have hh := hpos (w + t • v)
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hvv,
    mul_zero, add_zero, ← hs v w] at hh
  linarith [he]

/-- Positivity in fixed finite-dimensional normal directions persists
near the center; the ambient tangent direction need not be finite-dimensional. -/
theorem eventually_pos_normal [FiniteDimensional ℝ N]
    (B : K × N → Hessian (K × N)) (hB : ContinuousAt B 0)
    (hpos : ∀ v : N, v ≠ 0 → 0 < B 0 (0,v) (0,v)) :
    ∀ᶠ z in 𝓝 (0 : K × N), ∀ v : N, v ≠ 0 → 0 < B z (0,v) (0,v) := by
  letI : ProperSpace N := FiniteDimensional.proper ℝ N
  let S := Metric.sphere (0 : N) 1
  have hK : IsCompact S := isCompact_sphere (0 : N) 1
  let F : (K × N) × N → ℝ := fun q => B q.1 (0,q.2) (0,q.2)
  let A : Set ((K × N) × N) := {q | 0 < F q}
  have hA (u : N) (hu : u ∈ S) : A ∈ 𝓝 (0 : K × N) ×ˢ 𝓝 u := by
    have huz : u ≠ 0 := by rintro rfl; simp [S] at hu
    have hij : ContinuousAt (fun q : (K × N) × N => ((0 : K),q.2)) (0,u) :=
      continuousAt_const.prodMk continuousAt_snd
    have hBc : ContinuousAt (fun q : (K × N) × N => B q.1) (0,u) :=
      ContinuousAt.comp_of_eq hB continuousAt_fst (rfl : ((0 : K × N),u).1 = 0)
    have hF : ContinuousAt F (0,u) := (hBc.clm_apply hij).clm_apply hij
    have hF' : A ∈ 𝓝 ((0 : K × N),u) := hF (Ioi_mem_nhds (hpos u huz))
    rwa [nhds_prod_eq] at hF'
  obtain ⟨W,hW,Y,hY,hWY⟩ := Filter.mem_prod_iff.mp (hK.mem_prod_nhdsSet_of_forall hA)
  filter_upwards [hW] with z hz v hv
  let a : ℝ := ‖v‖⁻¹
  have ha : 0 < a := inv_pos.mpr (norm_pos_iff.mpr hv)
  have hw : a • v ∈ S := by
    change dist (a • v) 0 = 1
    rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos ha]
    exact inv_mul_cancel₀ (norm_pos_iff.mpr hv).ne'
  have he : 0 < B z (0,a • v) (0,a • v) :=
    show (z,a • v) ∈ A from hWY ⟨hz,subset_of_mem_nhdsSet hY hw⟩
  have hm : ((0 : K),a • v) = a • ((0 : K),v) := by simp
  rw [hm] at he
  simp only [map_smul,smul_apply,smul_eq_mul] at he
  by_contra! hn
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos ha.le
    (mul_nonpos_of_nonneg_of_nonpos ha.le hn))) he

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem line_deriv (f : E → ℝ) (u v : E) (t : ℝ)
    (hf : DifferentiableAt ℝ f (u+t • v)) :
    deriv (fun r : ℝ => f (u+r • v)) t = fderiv ℝ f (u+t • v) v := by
  have h := ((hasDerivAt_id t).smul_const v).const_add u
  simpa only [one_smul,Function.comp_def,id_eq] using (HasFDerivAt.comp_hasDerivAt t hf.hasFDerivAt h).deriv

private theorem line_deriv2 (f : E → ℝ) (u v : E) (t : ℝ) {U : Set E}
    (hU : IsOpen U) (hx : u+t • v ∈ U) (hf : ContDiffOn ℝ 2 f U) :
    deriv (deriv (fun r : ℝ => f (u+r • v))) t =
      fderiv ℝ (fderiv ℝ f) (u+t • v) v v := by
  let l := fun r : ℝ => u+r • v
  have hc : Continuous l := continuous_const.add (continuous_id.smul continuous_const)
  have he : (deriv (fun r : ℝ => f (l r))) =ᶠ[𝓝 t]
      (fun r => fderiv ℝ f (l r) v) := by
    filter_upwards [(hU.preimage hc).mem_nhds hx] with r hr
    exact line_deriv f u v r (((hf (l r) hr).contDiffAt (hU.mem_nhds hr)).differentiableAt (by decide))
  let ev : (E →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
  have hd : ContDiffOn ℝ 1 (fderiv ℝ f) U := hf.fderiv_of_isOpen hU (by norm_num)
  have hδ := ((hd (l t) hx).contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero
  have hl := ((hasDerivAt_id t).smul_const v).const_add u
  rw [he.deriv_eq]
  simpa only [one_smul,Function.comp_def,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply,id_eq,ev,l] using
    (HasFDerivAt.comp_hasDerivAt t (ev.hasFDerivAt.comp (l t) hδ.hasFDerivAt) hl).deriv

private theorem line_mono_of_second (f : E → ℝ) (u v : E) {U : Set E}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U)
    (hm : MapsTo (fun t : ℝ => u+t • v) (Icc 0 1) U)
    (h₀ : fderiv ℝ f u v = 0)
    (hh : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ fderiv ℝ (fderiv ℝ f) (u+t • v) v v) :
    f u ≤ f (u+v) := by
  let g := fun t : ℝ => f (u+t • v)
  let l := fun t : ℝ => u+t • v
  have hl : ContDiff ℝ 2 l := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hL : IsOpen (l ⁻¹' U) := hU.preimage hl.continuous
  have hg : ContDiffOn ℝ 2 g (l ⁻¹' U) := hf.comp hl.contDiffOn (fun _ hx => hx)
  have hd : ContDiffOn ℝ 1 (deriv g) (l ⁻¹' U) := hg.deriv_of_isOpen hL (by norm_num)
  have hmono : MonotoneOn (deriv g) (Icc 0 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 1) (hd.continuousOn.mono hm)
      (hd.differentiableOn one_ne_zero |>.mono (interior_subset.trans hm)) (by
        intro t ht
        rw [line_deriv2 f u v t hU (hm (interior_subset ht)) hf]
        exact hh t (interior_subset ht))
  have hu : u ∈ U := by simpa using hm (show (0 : ℝ) ∈ Icc 0 1 from ⟨le_rfl,zero_le_one⟩)
  have hg₀ : deriv g 0 = 0 := by
    have he := line_deriv f u v 0 (by
      simpa using ((hf u hu).contDiffAt (hU.mem_nhds hu)).differentiableAt (by decide))
    simpa [g,h₀] using he
  have hmono' : MonotoneOn g (Icc 0 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 1) (hg.continuousOn.mono hm)
      (hg.differentiableOn (by decide) |>.mono (interior_subset.trans hm)) (by
        intro t ht
        have hi : t ∈ Icc (0 : ℝ) 1 := interior_subset ht
        rw [← hg₀]
        exact hmono ⟨le_rfl,zero_le_one⟩ hi hi.1)
  simpa [g] using hmono' ⟨le_rfl,zero_le_one⟩ ⟨zero_le_one,le_rfl⟩ zero_le_one

/-- A flat critical slice and a positive transverse Hessian give an actual
local minimum at the origin, including zero-dimensional normal factors. -/
theorem localMin_flat_of_positive [FiniteDimensional ℝ N] (f : K × N → ℝ)
    (U : Set (K × N)) (hU : IsOpen U) (h0 : 0 ∈ U)
    (hf : ContDiffOn ℝ 2 f U)
    (hflat : ∀ k : K, (k,0) ∈ U → fderiv ℝ f (k,0) = 0)
    (hpos : ∀ v : N, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ f) 0 (0,v) (0,v)) :
    IsLocalMin f 0 := by
  have h1 : ContDiffOn ℝ 1 (fderiv ℝ f) U := hf.fderiv_of_isOpen hU (by norm_num)
  have h2 : ContDiffOn ℝ 0 (fderiv ℝ (fderiv ℝ f)) U := h1.fderiv_of_isOpen hU (by norm_num)
  have hnear := eventually_pos_normal (fderiv ℝ (fderiv ℝ f))
    ((h2.continuousOn 0 h0).continuousAt (hU.mem_nhds h0)) hpos
  have hn : (U ∩ {z | ∀ v : N, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ f) z (0,v) (0,v)}) ∈ 𝓝 0 :=
    inter_mem (hU.mem_nhds h0) hnear
  obtain ⟨ε,hε,hεs⟩ := Metric.mem_nhds_iff.mp hn
  filter_upwards [Metric.ball_mem_nhds (0 : K × N) hε] with p hp
  obtain ⟨k,n⟩ := p
  have hp' : max ‖k‖ ‖n‖ < ε := by simpa [Metric.mem_ball,dist_zero_right,Prod.norm_def] using hp
  have hk := (max_lt_iff.mp hp').1
  have hn' := (max_lt_iff.mp hp').2
  have hflatline : MapsTo (fun t : ℝ => (0 : K × N) + t • (k,0)) (Icc 0 1)
      (Metric.ball 0 ε) := by
    intro t ht
    dsimp only
    rw [zero_add]
    change (t • k, t • (0 : N)) ∈ Metric.ball 0 ε
    have h := mul_le_of_le_one_left (norm_nonneg k) ht.2
    simpa [Metric.mem_ball,dist_zero_right,Prod.norm_def,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg ht.1,hε] using lt_of_le_of_lt h hk
  have hnormal : MapsTo (fun t : ℝ => ((k,0) : K × N) + t • (0,n)) (Icc 0 1)
      (Metric.ball 0 ε) := by
    intro t ht
    have h := mul_le_of_le_one_left (norm_nonneg n) ht.2
    simpa [Metric.mem_ball,dist_zero_right,Prod.norm_def,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg ht.1,hk] using lt_of_le_of_lt h hn'
  have hleft : f 0 ≤ f (k,0) := by
    let g := fun t : ℝ => f ((0 : K × N) + t • (k,0))
    have hS : MapsTo (fun t : ℝ => (0 : K × N) + t • (k,0)) (Icc 0 1) U :=
      fun _ ht => (hεs (hflatline ht)).1
    have hg : ContDiffOn ℝ 2 g (Icc 0 1) :=
      hf.comp (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffOn hS
    have hm : MonotoneOn g (Icc 0 1) := monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      hg.continuousOn (hg.differentiableOn (by decide) |>.mono interior_subset) (by
        intro t ht
        have htU := hS (interior_subset ht)
        have hd := ((hf _ htU).contDiffAt (hU.mem_nhds htU)).differentiableAt (by decide)
        rw [line_deriv _ _ _ _ hd]
        have he : (0 : K × N) + t • (k,0) = (t • k,0) := by simp
        rw [he, hflat _ (he ▸ htU), zero_apply])
    change f (0,0) ≤ f (k,0)
    simpa [g] using hm ⟨le_rfl,zero_le_one⟩ ⟨zero_le_one,le_rfl⟩ zero_le_one
  have hright : f (k,0) ≤ f (k,n) := by
    have hu : (k,0) ∈ U := by
      simpa using (hεs (hnormal (show (0 : ℝ) ∈ Icc 0 1 from ⟨le_rfl,zero_le_one⟩))).1
    have he := line_mono_of_second f (k,0) (0,n) hU hf
      (fun _ ht => (hεs (hnormal ht)).1) (by rw [hflat k hu,zero_apply])
      (fun t ht => by
        by_cases h : n = 0
        · subst n
          change 0 ≤ fderiv ℝ (fderiv ℝ f) _ (0 : K × N) (0 : K × N)
          simp
        · exact ((hεs (hnormal ht)).2 n h).le)
    simpa using he
  exact hleft.trans hright

/-- In the genuine flat coordinates, a nonminimum has a strictly
negative transverse direction whenever the transverse Hessian is
nondegenerate. -/
theorem negative_normal_of_not_localMin [FiniteDimensional ℝ N] (f : K × N → ℝ)
    (U : Set (K × N)) (hU : IsOpen U) (h0 : 0 ∈ U)
    (hf : ContDiffOn ℝ 2 f U)
    (hflat : ∀ k : K, (k,0) ∈ U → fderiv ℝ f (k,0) = 0)
    (hnd : ∀ v : N, (∀ w : N, fderiv ℝ (fderiv ℝ f) 0 (0,v) (0,w) = 0) → v = 0)
    (hmin : ¬ IsLocalMin f 0) :
    ∃ v : N, fderiv ℝ (fderiv ℝ f) 0 (0,v) (0,v) < 0 := by
  by_contra! hn
  let j := ContinuousLinearMap.inr ℝ K N
  let B : Hessian N := (fderiv ℝ (fderiv ℝ f) 0).bilinearComp j j
  have hs : IsSymmSndFDerivAt ℝ f 0 :=
    ((hf 0 h0).contDiffAt (hU.mem_nhds h0)).isSymmSndFDerivAt (by simp)
  apply hmin (localMin_flat_of_positive f U hU h0 hf hflat ?_)
  exact positive_of_nonnegative_nondegenerate B (fun v w => hs (0,v) (0,w)) hn hnd


/-- A nonminimum with a flat nondegenerate transverse chart has an open
neighborhood of nonminima. This statement works even when the model
splitting varies from one critical point to another. -/
theorem eventually_not_localMin_of_flat_chart {M : Type*} [TopologicalSpace M]
    [FiniteDimensional ℝ N] (f : M → ℝ) (x : M) (e : OpenPartialHomeomorph M (K × N))
    (hx : x ∈ e.source) (hc : e x = 0)
    (hf : ContDiffOn ℝ 2 (f ∘ e.symm) e.target)
    (hflat : ∀ k : K, (k,0) ∈ e.target → fderiv ℝ (f ∘ e.symm) (k,0) = 0)
    (hnd : ∀ v : N, (∀ w : N,
      fderiv ℝ (fderiv ℝ (f ∘ e.symm)) 0 (0,v) (0,w) = 0) → v = 0)
    (hmin : ¬ IsLocalMin f x) : ∀ᶠ y in 𝓝 x, ¬ IsLocalMin f y := by
  have hmin' : ¬ IsLocalMin (f ∘ e.symm) 0 := by
    rw [← hc, NativeHessianMinimum.localMin_chart_iff f e hx]
    exact hmin
  have hh : 0 ∈ e.target := hc ▸ e.map_source hx
  obtain ⟨v,hv⟩ := negative_normal_of_not_localMin (f ∘ e.symm)
    e.target e.open_target hh hf hflat hnd hmin'
  have hhn : ∀ᶠ z in 𝓝 (e x), ¬ IsLocalMin (f ∘ e.symm) z := by
    rw [hc]
    exact NativeHessianMinimum.eventually_not_localMin_chart
      (f ∘ e.symm) e.open_target hf hh (Or.inr ⟨(0,v),hv⟩)
  filter_upwards [(e.continuousAt hx).eventually hhn, e.open_source.mem_nhds hx] with y hy hye
  exact fun hym => hy ((NativeHessianMinimum.localMin_chart_iff f e hye).2 hym)

end CannasHarness.NativeFlatNormalMinimum
