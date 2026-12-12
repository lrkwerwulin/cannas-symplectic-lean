import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 7000000
noncomputable section
open Set Function
open scoped ContDiff Topology BigOperators
namespace CannasHarness.Chapter28ActualMarkedQuadraticCutoff

variable {J K Y S:Type} [Fintype J] [Fintype K]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup S] [NormedSpace ℝ S]

/-- The actual marked real/complex coordinates give a
polynomial invariant energy, rather than using an arbitrary
smooth bump which could fail to preserve slice phases. -/
def actualMarkedCutoffEnergy (F:Y≃L[ℝ](J→ℝ)) (Ψ:S≃L[ℝ](K→ℂ)) (x:Y×S) : ℝ :=
  (∑ j:J,(F x.1 j)^2)+(∑ i:K,Complex.normSq (Ψ x.2 i))

theorem actualMarkedCutoffEnergy_nonneg (F:Y≃L[ℝ](J→ℝ)) (Ψ:S≃L[ℝ](K→ℂ)) (x:Y×S) :
    0≤actualMarkedCutoffEnergy F Ψ x :=
  add_nonneg (Finset.sum_nonneg (fun _ _↦sq_nonneg _)) (Finset.sum_nonneg (fun _ _↦Complex.normSq_nonneg _))

theorem actualMarkedCutoffEnergy_zero (F:Y≃L[ℝ](J→ℝ)) (Ψ:S≃L[ℝ](K→ℂ)) :
    actualMarkedCutoffEnergy F Ψ 0=0 := by
  simp [actualMarkedCutoffEnergy]

theorem actualMarkedCutoffEnergy_contDiff (F:Y≃L[ℝ](J→ℝ)) (Ψ:S≃L[ℝ](K→ℂ)) :
    ContDiff ℝ ∞ (actualMarkedCutoffEnergy F Ψ) := by
  have hF : ContDiff ℝ ∞ (fun x:Y×S↦∑j:J,(F x.1 j)^2) := by
    apply ContDiff.sum
    intro j _
    let D : Y→L[ℝ]ℝ := (ContinuousLinearMap.proj j).comp F.toContinuousLinearMap
    exact (D.contDiff.comp contDiff_fst).pow 2
  have hS : ContDiff ℝ ∞ (fun x:Y×S↦∑i:K,Complex.normSq (Ψ x.2 i)) := by
    apply ContDiff.sum
    intro i _
    let D : S→L[ℝ]ℂ := (ContinuousLinearMap.proj i).comp Ψ.toContinuousLinearMap
    have hr : ContDiff ℝ ∞ (fun x:Y×S↦(Ψ x.2 i).re) :=
      (Complex.reCLM.comp D).contDiff.comp contDiff_snd
    have hi : ContDiff ℝ ∞ (fun x:Y×S↦(Ψ x.2 i).im) :=
      (Complex.imCLM.comp D).contDiff.comp contDiff_snd
    exact (hr.mul hr).add (hi.mul hi)
  exact hF.add hS

theorem actualMarkedCutoffEnergy_controls_norm
    (F:Y≃L[ℝ](J→ℝ)) (Ψ:S≃L[ℝ](K→ℂ)) (x:Y×S) (r:ℝ) (hr:0≤r)
    (hx:actualMarkedCutoffEnergy F Ψ x≤r^2) :
    ‖(F.prodCongr Ψ) x‖≤r := by
  let a := F x.1
  let b := Ψ x.2
  have ha₀ : 0≤∑j:J,(a j)^2 := Finset.sum_nonneg (fun _ _↦sq_nonneg _)
  have hb₀ : 0≤∑i:K,Complex.normSq (b i) := Finset.sum_nonneg (fun _ _↦Complex.normSq_nonneg _)
  have ha (j:J) : (a j)^2≤actualMarkedCutoffEnergy F Ψ x :=
    (Finset.single_le_sum (fun i (_:i∈Finset.univ)↦sq_nonneg (a i)) (Finset.mem_univ j)).trans
      (le_add_of_nonneg_right hb₀)
  have hb (i:K) : Complex.normSq (b i)≤actualMarkedCutoffEnergy F Ψ x :=
    (Finset.single_le_sum (fun j (_:j∈Finset.univ)↦Complex.normSq_nonneg (b j)) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left ha₀)
  change max ‖a‖ ‖b‖≤r
  refine max_le ?_ ?_
  · apply (pi_norm_le_iff_of_nonneg hr).mpr
    intro j
    exact (sq_le_sq₀ (norm_nonneg _) hr).mp (by rw [Real.norm_eq_abs,sq_abs]; exact (ha j).trans hx)
  · apply (pi_norm_le_iff_of_nonneg hr).mpr
    intro i
    exact (sq_le_sq₀ (norm_nonneg _) hr).mp (by rw [Complex.sq_norm]; exact (hb i).trans hx)

section Phase
variable {H:Type} [Group H]

theorem actualMarkedCutoffEnergy_preserved
    (F:Y≃L[ℝ](J→ℝ)) (Ψ:S≃L[ℝ](K→ℂ))
    (ρ:H→*(S≃L[ℝ]S)) (χ:H→K→Circle)
    (hχ:∀h:H,∀w:S,∀i:K,Ψ (ρ h w) i=(χ h i:ℂ)*Ψ w i) (h:H) (x:Y×S) :
    actualMarkedCutoffEnergy F Ψ (x.1,ρ h x.2)=actualMarkedCutoffEnergy F Ψ x := by
  change (∑ j:J,(F x.1 j)^2)+(∑ i:K,Complex.normSq (Ψ (ρ h x.2) i))=
    (∑ j:J,(F x.1 j)^2)+(∑ i:K,Complex.normSq (Ψ x.2 i))
  apply congrArg ((∑ j:J,(F x.1 j)^2)+·)
  apply Finset.sum_congr rfl
  intro i _
  rw [hχ,Complex.normSq_eq_norm_sq,Complex.norm_mul,Circle.norm_coe,one_mul,Complex.normSq_eq_norm_sq]

/-- A genuine invariant smooth cutoff in the original
transverse components, equal to one on a whole invariant
neighborhood and with actual compact support staying inside
the supplied open neighborhood of the real center. -/
theorem exists_actualMarkedQuadraticCutoff
    (F:Y≃L[ℝ](J→ℝ)) (Ψ:S≃L[ℝ](K→ℂ))
    (ρ:H→*(S≃L[ℝ]S)) (χ:H→K→Circle)
    (hχ:∀h:H,∀w:S,∀i:K,Ψ (ρ h w) i=(χ h i:ℂ)*Ψ w i)
    (U:Set (Y×S)) (hU:IsOpen U) (h0:(0:Y×S)∈U) :
    ∃b:Y×S→ℝ,∃V K₀:Set (Y×S),
      ContDiff ℝ ∞ b ∧ IsOpen V ∧ (0:Y×S)∈V ∧
      IsCompact K₀ ∧ IsClosed K₀ ∧ V⊆K₀ ∧ K₀⊆U ∧ tsupport b⊆K₀ ∧
      (∀x∈V,b x=1) ∧ (∀x,0≤b x ∧ b x≤1) ∧
      ∀h:H,∀x:Y×S, ((x.1,ρ h x.2)∈V↔x∈V) ∧
        ((x.1,ρ h x.2)∈K₀↔x∈K₀) ∧ b (x.1,ρ h x.2)=b x := by
  let Q := F.prodCongr Ψ
  let en : Y×S→ℝ := actualMarkedCutoffEnergy F Ψ
  have hOp : IsOpen (Q.symm ⁻¹' U) := hU.preimage Q.symm.continuous
  have hCtr : (0:(J→ℝ)×(K→ℂ))∈Q.symm ⁻¹' U := by change Q.symm 0∈U; rw [map_zero]; exact h0
  obtain ⟨δ,hδ,hB⟩ := Metric.isOpen_iff.mp hOp _ hCtr
  let r : ℝ := δ/2
  let R : ℝ := r^2
  have hr : 0<r := half_pos hδ
  have hR : 0<R := sq_pos_of_pos hr
  let ψ : ContDiffBump (0:ℝ) := ⟨R/2,R,half_pos hR,half_lt_self hR⟩
  let b : Y×S→ℝ := (ψ:ℝ→ℝ) ∘ en
  have hen := actualMarkedCutoffEnergy_contDiff F Ψ
  let V := en ⁻¹' Iio (R/2)
  let K₀ := en ⁻¹' Iic R
  have hV : IsOpen V := isOpen_Iio.preimage hen.continuous
  have hKV : IsClosed K₀ := isClosed_Iic.preimage hen.continuous
  have hK (x:Y×S) (hx:x∈K₀) : Q x∈Metric.closedBall (0:((J→ℝ)×(K→ℂ))) r := by
    rw [Metric.mem_closedBall,dist_zero_right]
    exact actualMarkedCutoffEnergy_controls_norm F Ψ x r hr.le hx
  have hKU : K₀⊆U := by
    intro x hx
    have hh := hB (Metric.closedBall_subset_ball (half_lt_self hδ) (hK x hx))
    change Q.symm (Q x)∈U at hh
    rwa [ContinuousLinearEquiv.symm_apply_apply] at hh
  have hCompact : IsCompact K₀ := (Q.toHomeomorph.isCompact_preimage.mpr (isCompact_closedBall _ _)).of_isClosed_subset
    hKV hK
  refine ⟨b,V,K₀,ψ.contDiff.comp hen,hV,?_,hCompact,hKV,?_,hKU,?_,?_,fun x↦⟨ψ.nonneg' (en x),ψ.le_one⟩,?_⟩
  · change en 0<R/2
    have he0 : en 0=0 := actualMarkedCutoffEnergy_zero F Ψ
    rw [he0]
    exact half_pos hR
  · intro x hx
    exact (le_of_lt hx).trans (half_lt_self hR).le
  · refine closure_minimal ?_ hKV
    intro x hx
    by_contra hn
    have he : R≤en x := le_of_lt (lt_of_not_ge hn)
    have hb : ψ (en x)=0 := ψ.zero_of_le_dist (by rw [dist_zero_right,Real.norm_eq_abs,abs_of_nonneg (actualMarkedCutoffEnergy_nonneg F Ψ x)]; exact he)
    exact hx hb
  · intro x hx
    apply ψ.one_of_mem_closedBall
    rw [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs,abs_of_nonneg (actualMarkedCutoffEnergy_nonneg F Ψ x)]
    exact le_of_lt hx
  · intro h x
    have he : en (x.1,ρ h x.2)=en x := actualMarkedCutoffEnergy_preserved F Ψ ρ χ hχ h x
    exact ⟨by change en (x.1,ρ h x.2)<R/2 ↔ en x<R/2; rw [he],
      by change en (x.1,ρ h x.2)≤R ↔ en x≤R; rw [he],congrArg (ψ:ℝ→ℝ) he⟩

end Phase
end CannasHarness.Chapter28ActualMarkedQuadraticCutoff
