import CannasHarness.CodexAIGCChapter26WeightedCylinderSmooth

/-! §26.2 PDF173:b007: actual smooth primitive for the difference between
a positive-degree closed form and its normalized inverse-translation Haar average. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold Topology BigOperators
open Set Filter MeasureTheory
namespace CannasHarness.Smooth.Ch26InvariantExtension
open Ch17TopFormLinearity

section Linear
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] {k : ℕ}

private theorem endpoint_extForm_smul (r : ℝ) (A : Form E M k) :
    (r • A).exteriorDerivative = r • A.exteriorDerivative := by
  funext p
  let e := chartAt E p
  let s := e.target
  let y := e p
  let D := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e p
  have hy : y ∈ s := e.map_source (mem_chart_source E p)
  have hs : UniqueDiffWithinAt ℝ s y := e.open_target.uniqueDiffOn y hy
  have he : Form.inChart (r • A) p = r • Form.inChart A p := by
    funext y
    ext v
    rfl
  change (extDerivWithin (Form.inChart (r • A) p) s y).compContinuousLinearMap D =
    r • (extDerivWithin (Form.inChart A p) s y).compContinuousLinearMap D
  rw [he, extDerivWithin_smul r _ hs]
  ext v
  rfl

private theorem endpoint_pullback_id (A : Form E M k) :
    Form.pullback (E := E) (F := E) id A = A := by
  funext p
  let D : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) id p
  have hD : D = ContinuousLinearMap.id ℝ E := mfderiv_id
  change (A p).compContinuousLinearMap D = A p
  rw [hD]
  rfl
end Linear

section Haar
variable {D G : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
local notation "ID" => 𝓘(ℝ,D)
local notation "IH" => (ModelWithCorners.prod 𝓘(ℝ,ℝ) (ModelWithCorners.prod 𝓘(ℝ,D) 𝓘(ℝ,D)))
local notation "μH" => (Ch26CEH1.whiteheadCompactHaar (G := G))

omit [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
private theorem weightedCylinder_endpoint {U : Set G}
    {k : ℕ} (H : ℝ × (G × G) → G)
    (hH : ContMDiffOn IH ID ∞ H (univ ×ˢ (U ×ˢ univ)))
    (h₀ : ∀ g ∈ U, ∀ x, H (0,(g,x)) = x)
    (h₁ : ∀ g ∈ U, ∀ x, H (1,(g,x)) = g⁻¹ * x)
    (α : Form D G (k+1)) (hα : α.IsSmooth) (hc : α.IsClosed)
    (φ : G → ℝ) (hsp : tsupport φ ⊆ U) (g : G) :
    (weightedCylinderPrimitive φ H α g).exteriorDerivative =
      φ g • (Form.pullback (E := D) (fun x => g⁻¹*x) α - α) := by
  unfold weightedCylinderPrimitive
  rw [endpoint_extForm_smul]
  by_cases hg : g ∈ U
  · rw [manifoldCylinderPrimitive_endpoint (localCylinderSlice H g)
      (localCylinderSlice_smooth H hH hg) α hα hc]
    have H0 : (fun x => localCylinderSlice H g (0,x)) = id := funext (h₀ g hg)
    have H1 : (fun x => localCylinderSlice H g (1,x)) = fun x => g⁻¹*x := funext (h₁ g hg)
    rw [H0,H1,endpoint_pullback_id]
  · have he : φ g = 0 := by
      by_contra h
      exact hg (hsp (subset_tsupport _ h))
    simp only [he,zero_smul]

set_option backward.isDefEq.respectTransparency false in
/-- The actual finite partition sum has the desired unweighted endpoint
difference after Haar integration. -/
theorem finitePartitionCylinderPrimitive_endpoint {ι : Type*} [Fintype ι]
    (U : ι → Set G) (H : ι → ℝ × (G × G) → G)
    (ρ : SmoothPartitionOfUnity ι ID G univ) (hρ : ρ.IsSubordinate U)
    (ho : ∀ i, IsOpen (U i))
    (hH : ∀ i, ContMDiffOn IH ID ∞ (H i) (univ ×ˢ (U i ×ˢ univ)))
    (h₀ : ∀ i, ∀ g ∈ U i, ∀ x, H i (0,(g,x)) = x)
    (h₁ : ∀ i, ∀ g ∈ U i, ∀ x, H i (1,(g,x)) = g⁻¹*x)
    {k : ℕ} (α : Form D G (k+1)) (hα : α.IsSmooth) (hc : α.IsClosed) :
    ∃ K : Form D G k, K.IsSmooth ∧ K.exteriorDerivative = haarAverageForm α - α := by
  let F (i : ι) : SmoothForms (E := D) (M := G) k :=
    ⟨averageWeightedCylinderPrimitive (ρ i) (H i) α,
      averageWeightedCylinderPrimitive_smooth (ho i) (H i) (hH i) α hα
        (ρ i) (ρ i).contMDiff (hρ i)⟩
  let K := ∑ i, F i
  refine ⟨K.val,K.property,?_⟩
  let d : SmoothForms (E := D) (M := G) k →ₗ[ℝ] SmoothForms (E := D) (M := G) (k+1) :=
    smoothExteriorDerivative rfl
  have hd := map_sum d (fun i : ι => F i) Finset.univ
  have he := congrArg Subtype.val hd
  change K.val.exteriorDerivative = (↑(∑ i, d (F i)) : Form D G (k+1)) at he
  rw [he,Submodule.coe_sum]
  funext p
  rw [Finset.sum_apply]
  let a : D [⋀^Fin (k+1)]→L[ℝ] ℝ := α p
  let b (g : G) : D [⋀^Fin (k+1)]→L[ℝ] ℝ := inverseTranslateCoeff α p g
  let f (i : ι) (g : G) : D [⋀^Fin (k+1)]→L[ℝ] ℝ := ρ i g • (b g - a)
  have hf (i : ι) : (d (F i)).val p = ∫ g, f i g ∂μH := by
    have hd' := averageWeightedCylinderPrimitive_exteriorDerivative (ho i) (H i) (hH i)
      α hα (ρ i) (ρ i).contMDiff (hρ i) p
    change (d (F i)).val p = _ at hd'
    refine hd'.trans ?_
    let B : G → D [⋀^Fin (k+1)]→L[ℝ] ℝ := fun g =>
      (weightedCylinderPrimitive (ρ i) (H i) α g).exteriorDerivative p
    change (∫ g, B g ∂μH) = ∫ g, f i g ∂μH
    apply integral_congr_ae
    apply Eventually.of_forall
    intro g
    exact congrFun (weightedCylinder_endpoint (H i) (hH i) (h₀ i) (h₁ i)
      α hα hc (ρ i) (hρ i) g) p
  letI : IsFiniteMeasure μH := ⟨by rw [Ch26CEH1.whiteheadCompactHaar_univ]; simp⟩
  have hb : Continuous b := inverseTranslateCoeff_continuous α hα p
  have hi (i : ι) : Integrable (f i) μH :=
    ((ρ i).contMDiff.continuous.smul (hb.sub continuous_const)).integrable_of_hasCompactSupport
      (isClosed_tsupport _).isCompact
  have hbi : Integrable b μH := inverseTranslateCoeff_integrable α hα p
  have hsum (g : G) : (∑ i, f i g) = b g - a := by
    change (∑ i, ρ i g • (b g - a)) = _
    rw [← Finset.sum_smul]
    have h := ρ.sum_eq_one (mem_univ g)
    rw [finsum_eq_sum_of_fintype] at h
    rw [h,one_smul]
  have hnorm : (∫ _g : G, a ∂μH) = a := by
    rw [integral_const]
    change (μH univ).toReal • a = a
    rw [Ch26CEH1.whiteheadCompactHaar_univ]
    simp
  change (∑ i, (d (F i)).val p) = (∫ g, b g ∂μH) - a
  simp only [hf]
  rw [← integral_finsetSum Finset.univ (fun i _ => hi i)]
  simp only [hsum]
  rw [integral_sub hbi (integrable_const a),hnorm]

/-- Every native smooth closed positive-degree form on a compact connected
real Lie group differs from its genuine Haar average by an exact smooth form. -/
theorem exists_haarAverageForm_sub_exact [T2Space G] [ConnectedSpace G]
    {k : ℕ} (α : Form D G (k+1)) (hα : α.IsSmooth) (hc : α.IsClosed) :
    ∃ K : Form D G k, K.IsSmooth ∧ K.exteriorDerivative = haarAverageForm α - α := by
  obtain ⟨n,U,H,ρ,hρ,ho,hH,h₀,h₁⟩ := exists_finite_inverseTranslation_partition (D := D) (G := G)
  exact finitePartitionCylinderPrimitive_endpoint U H ρ hρ ho hH
    (fun i => h₀ i 0 le_rfl) (fun i => h₁ i 1 le_rfl) α hα hc
end Haar

#print axioms finitePartitionCylinderPrimitive_endpoint
#print axioms exists_haarAverageForm_sub_exact
end CannasHarness.Smooth.Ch26InvariantExtension
