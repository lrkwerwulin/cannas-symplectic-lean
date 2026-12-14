import CannasHarness.Chapter30ActualNativePencilNondegenerateChart

/-! Uniform nondegeneracy on one genuine small clock around the
compact reference quotient. Compactness is used for the product
of the buffered Moser parameter with the whole original quotient,
not merely along each point separately. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
noncomputable section
open Set Function Filter Topology Manifold Module Matrix
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualJointPencil
open Ch30NativeChern Ch30ActualBasicBand Ch30LiteralLiouville

variable {E Q ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ,E) ∞ Q]
  [Fintype ι] [DecidableEq ι]
local notation "IE" => 𝓘(ℝ,E)
local notation "A₂" => E [⋀^Fin 2]→L[ℝ]ℝ
local notation:max "Clock(" r ")" => BookNativeMomentClock r
local notation:max "Band(" r ")" => Q×Clock(r)
local notation:max "Spacetime(" r ")" => Clock(r)×(ℝ×Q)

theorem actual_native_clock_pencil_nondegenerate_locus_open {r : ℝ}
    (b : Basis ι ℝ E) (w₀ β : Form E Q 2) (hW : w₀.IsSmooth) (hβ : β.IsSmooth)
    (Γ : Form (E×ℝ) (Band(r)) 2) (hΓ : Γ.IsSmooth) :
    IsOpen {z : Spacetime(r) | actualNativeTwoAtNondegenerate
      (actualNativeClockRelativePencil w₀ β Γ z.2.1 z.1) z.2.2} := by
  let P := actualNativeClockRelativePencil w₀ β Γ
  rw [isOpen_iff_mem_nhds]
  intro z hz
  let p := z.2.2
  let τ := z.1
  let c := chartAt E p
  let d := chartAt ℝ τ
  have hp : p∈c.source := mem_chart_source _ _
  have hτ : τ∈d.source := mem_chart_source _ _
  let f : Spacetime(r)→ℝ×(E×ℝ) := fun v => (v.2.1,(c v.2.2,d v.1))
  have hs : Continuous (fun v : Spacetime(r) => v.2.1) := continuous_fst.comp continuous_snd
  have hq : Continuous (fun v : Spacetime(r) => v.2.2) := continuous_snd.comp continuous_snd
  have ht : Continuous (Prod.fst : Spacetime(r)→Clock(r)) := continuous_fst
  have hc : ContinuousAt c p := c.continuousOn.continuousAt (c.open_source.mem_nhds hp)
  have hd : ContinuousAt d τ := d.continuousOn.continuousAt (d.open_source.mem_nhds hτ)
  have hcx : ContinuousAt (fun v : Spacetime(r) => c v.2.2) z := hc.comp hq.continuousAt
  have hdx : ContinuousAt (fun v : Spacetime(r) => d v.1) z := hd.comp ht.continuousAt
  have hf : ContinuousAt f z := hs.continuousAt.prodMk (hcx.prodMk hdx)
  let U : Set (ℝ×(E×ℝ)) := univ ×ˢ (c.target ×ˢ d.target)
  let C := fun v : ℝ×(E×ℝ) => Form.inChart (P v.1 (d.symm v.2.2)) p v.2.1
  let detC := fun v => (actualClockTwoMatrix b (C v)).det
  have hC : ContinuousOn C U :=
    (actual_native_clock_relative_pencil_joint_smooth w₀ β hW hβ Γ hΓ p τ).continuousOn
  have hM : ContinuousOn (fun v => actualClockTwoMatrix b (C v)) U := by
    apply continuousOn_pi.mpr
    intro i
    apply continuousOn_pi.mpr
    intro j
    exact (continuous_eval_const ![b i,b j]).comp_continuousOn hC
  have hDet : ContinuousOn detC U := continuous_id.matrix_det.comp_continuousOn hM
  have hU : IsOpen U := isOpen_univ.prod (c.open_target.prod d.open_target)
  have hF : f z∈U := ⟨mem_univ _,c.map_source hp,d.map_source hτ⟩
  have hDf : ContinuousAt detC (f z) := hDet.continuousAt (hU.mem_nhds hF)
  have hD : ContinuousAt (detC ∘ f) z := hDf.comp hf
  have hI (v : Spacetime(r)) (hvc : v.2.2∈c.source) (hvd : v.1∈d.source) :
      (detC ∘ f) v≠0 ↔ actualNativeTwoAtNondegenerate (P v.2.1 v.1) v.2.2 := by
    change (actualClockTwoMatrix b (Form.inChart (P v.2.1 (d.symm (d v.1))) p (c v.2.2))).det≠0 ↔ _
    rw [d.left_inv hvd,actual_clock_two_matrix_det_ne_zero_iff]
    have H := actual_native_two_at_nondegenerate_iff_chart (P v.2.1 v.1) p
      (c v.2.2) (c.map_source hvc)
    rw [c.left_inv hvc] at H
    exact H.symm
  have h0 := (hI z hp hτ).mpr hz
  have hNear : ∀ᶠ v in 𝓝 z, (detC ∘ f) v≠0 :=
    hD.preimage_mem_nhds ((isOpen_ne : IsOpen {x : ℝ | x≠0}).mem_nhds h0)
  have hqc := hq.continuousAt.preimage_mem_nhds (c.open_source.mem_nhds hp)
  have htd := ht.continuousAt.preimage_mem_nhds (d.open_source.mem_nhds hτ)
  filter_upwards [hNear,hqc,htd] with v hv hvq hvt
  exact (hI v hvq hvt).mp hv

theorem exists_actual_native_clock_pencil_uniform_nondegenerate [CompactSpace Q] {r : ℝ} (hr : 0<r)
    (b : Basis ι ℝ E) (w : SymplecticForm E Q) (β : Form E Q 2) (hβ : β.IsSmooth)
    (Γ : Form (E×ℝ) (Band(r)) 2) (hΓ : Γ.IsSmooth)
    (h₀ : Form.pullback (E:=E) (actualNativeClockSection (bookNativeBandZero r hr)) Γ=w.form) :
    ∃ ε : ℝ, 0<ε ∧ ε<r ∧
      ∀ (t : Clock(r)), |t.val|<ε → ∀ s∈Icc (-1:ℝ) 2,
        (actualNativeClockRelativePencil w.form β Γ s t).IsNondegenerate := by
  let P := actualNativeClockRelativePencil w.form β Γ
  let T : Set (ℝ×Q) := Icc (-1:ℝ) 2 ×ˢ univ
  let O : Set (Spacetime(r)) := {z | actualNativeTwoAtNondegenerate (P z.2.1 z.1) z.2.2}
  let t₀ := bookNativeBandZero r hr
  have hO : IsOpen O :=
    actual_native_clock_pencil_nondegenerate_locus_open b w.form β w.isSymplectic.1 hβ Γ hΓ
  have hT : IsCompact T := isCompact_Icc.prod isCompact_univ
  have hSub : {t₀} ×ˢ T ⊆ O := by
    rintro ⟨t,s,q⟩ ⟨ht,_⟩
    change t∈({t₀}:Set (Clock(r))) at ht
    rw [mem_singleton_iff] at ht
    change actualNativeTwoAtNondegenerate (P s t) q
    rw [ht,show P s t₀=w.form from actual_native_clock_pencil_at_zero_clock hr w.form β Γ h₀ s]
    exact w.isSymplectic.2.2 q
  obtain ⟨U,V,hU,_,h₀U,hTV,hUV⟩ := generalized_tube_lemma isCompact_singleton hT hO hSub
  have hMid : t₀∈U := h₀U (mem_singleton _)
  obtain ⟨δ,hδ,hBall⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hMid)
  let ε := min δ (r/2)
  refine ⟨ε,lt_min hδ (by linarith), (min_le_right _ _).trans_lt (by linarith),?_⟩
  intro t ht s hs q
  have hDist : t∈Metric.ball t₀ δ := by
    change dist t.val t₀.val<δ
    rw [Real.dist_eq,show t₀.val=0 from rfl,sub_zero]
    exact ht.trans_le (min_le_left _ _)
  have hX : (t,s,q)∈O := hUV ⟨hBall hDist,hTV ⟨hs,mem_univ _⟩⟩
  exact hX

#print axioms actual_native_clock_pencil_nondegenerate_locus_open
#print axioms exists_actual_native_clock_pencil_uniform_nondegenerate
end CannasHarness.Smooth.Ch30ActualJointPencil
