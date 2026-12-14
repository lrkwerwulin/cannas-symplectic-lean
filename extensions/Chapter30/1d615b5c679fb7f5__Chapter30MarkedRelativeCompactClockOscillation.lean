import CannasHarness.Chapter30MarkedActualSecondVariationalOperator

/-! Compact clock oscillation in the actual closed-domain subtype.
Continuity on the product is used only relative to that product,
including both time endpoints; there is no extension outside the
closed starting set or the closed clock. -/

set_option autoImplicit false
set_option warningAsError true
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 3000
set_option maxHeartbeats 360000

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set Filter
open scoped Topology Uniformity

local notation "I" => (Icc (0 : ℝ) 1)

section Relative
variable {X Y : Type} [NormedAddCommGroup X] [NormedAddCommGroup Y]

theorem marked_relative_product_norm_oscillation
    {S : Set X} {p : X} {f : X × ℝ → Y}
    (hf : ContinuousOn f (S ×ˢ I)) (hp : p ∈ S) {ε : ℝ} (hε : 0 < ε) :
    ∃ d > 0, ∀ q ∈ S, ‖q-p‖ < d → ∀ t ∈ I, ‖f (q,t)-f (p,t)‖ < ε := by
  let T : Set (X × ℝ) := S ×ˢ I
  let g : T → Y := fun z => f z.1
  have hg : Continuous g := continuousOn_iff_continuous_restrict.mp hf
  let j : I → T := fun t => ⟨(p,t.1),⟨hp,t.2⟩⟩
  have hj' : Continuous (fun t : I => (p,t.1)) :=
    continuous_const.prodMk continuous_subtype_val
  have hj : Continuous j := hj'.subtype_mk (fun t => ⟨hp,t.2⟩)
  letI : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  let K : Set T := j '' univ
  have hK : IsCompact K := isCompact_univ.image hj
  have hOpen : IsOpen {v : Y | ‖v‖ < ε} :=
    isOpen_lt (continuous_norm (E := Y)) continuous_const
  have h0 : (0:Y) ∈ {v : Y | ‖v‖ < ε} := by
    change ‖(0:Y)‖ < ε
    rw [norm_zero]
    exact hε
  have he : {v : Y × Y | ‖v.2-v.1‖ < ε} ∈ 𝓤 Y := by
    rw [uniformity_eq_comap_nhds_zero Y]
    exact Filter.preimage_mem_comap (m := fun v : Y × Y => v.2-v.1) (hOpen.mem_nhds h0)
  have hU := hK.uniformContinuousAt_of_continuousAt g (fun _ _ => hg.continuousAt) he
  obtain ⟨d,hd,hδ⟩ := Metric.mem_uniformity_dist.1 hU
  refine ⟨d,hd,?_⟩
  intro q hq hClose t ht
  let p' : T := j ⟨t,ht⟩
  let q' : T := ⟨(q,t),⟨hq,ht⟩⟩
  have hNear : dist p' q' < d := by
    change dist (p,t) (q,t) < d
    rw [dist_prod_same_right,dist_comm,dist_eq_norm]
    exact hClose
  have hmem : p' ∈ K := ⟨⟨t,ht⟩,mem_univ _,rfl⟩
  exact hδ hNear hmem

theorem marked_continuousOn_of_relative_norm_estimate
    {f : X → Y} {S : Set X}
    (h : ∀ p ∈ S, ∀ ε > 0, ∃ d > 0, ∀ q ∈ S, ‖q-p‖ < d → ‖f q-f p‖ < ε) :
    ContinuousOn f S := by
  rw [Metric.continuousOn_iff]
  simpa only [dist_eq_norm] using h

theorem marked_fixed_clock_norm_oscillation
    {f : ℝ → Y} (hf : ContinuousOn f I) {t : ℝ} (ht : t ∈ I)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ d > 0, ∀ s ∈ I, ‖s-t‖ < d → ‖f s-f t‖ < ε := by
  have h := Metric.continuousOn_iff.mp hf t ht ε hε
  simpa only [dist_eq_norm] using h

end Relative
end Cannas.ActualCoisotropicAffine
