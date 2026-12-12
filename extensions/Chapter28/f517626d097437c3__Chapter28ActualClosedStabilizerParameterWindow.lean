import CannasHarness.Chapter28ActualOriginalStockAmbientLinearization

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 16500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualClosedStabilizerParameterWindow
open CannasHarness.Smooth
open CannasHarness.NativeHaarWeightedDerivative
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualStockParameterRetraction
open CannasHarness.Chapter28ActualSourceActionCoordinateWindow
open CannasHarness.Chapter28ActualEmbeddedCompactParameterAverage

variable {N E M:Type} [Fintype N] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
local notation "G" => (N→Circle)
local notation "P" => (N→ℂ)
local notation "Dɢ" => CircleProductModel N
local notation "Iɢ" => 𝓘(ℝ,Dɢ)
local notation "Iₚ" => 𝓘(ℝ,P)
local notation "Iₘ" => 𝓘(ℝ,E)
local instance stockAtlas : ChartedSpace Dɢ G := standardCircleProductChartedSpace N

/-- The original full stabilizer at ANY original point is closed
in the genuine stock group, irrespective of connectedness,
regularity, or a supplied smooth stabilizer atlas. -/
theorem actualStockStabilizer_closed [T2Space M] (ψ:SmoothAction Dɢ G E M) (p:M) :
    IsClosed ((ψ.stabilizer p):Set G) := by
  change IsClosed {g:G|ψ.action g p=p}
  have h : ContMDiff Iɢ Iₘ ∞ (fun g:G↦ψ.action g p) :=
    ψ.smooth.comp (contMDiff_id.prodMk contMDiff_const)
  exact isClosed_eq h.continuous continuous_const

/-- At a point fixed by the indicated actual element, the x-jet
of the genuine centered chart action is the native derivative.
No other group element needs to fix that point. -/
theorem actualStockCenteredAction_jet_of_actualFixedElement (ψ:SmoothAction Dɢ G E M)
    (p:M) (h:ψ.stabilizer p) :
    HasFDerivAt (fun x:E↦actualSourceCenteredAction ψ p (x,h.val))
      (mfderiv Iₘ Iₘ (ψ.action h.val) p:E→L[ℝ]E) (0:E) := by
  have ha : ContMDiff Iₘ Iₘ ∞ (ψ.action h.val) :=
    ψ.smooth.comp (contMDiff_const.prodMk contMDiff_id)
  let L : E→L[ℝ]E := mfderiv Iₘ Iₘ (ψ.action h.val) p
  have hh : HasFDerivAt (centeredFixedPointChartMap p (ψ.action h.val)) L (0:E) :=
    centeredFixedPointChart_hasFDerivAt (D:=L) h.property
      (ha.mdifferentiableAt (x:=p) (by simp)).hasMFDerivAt
  have he : centeredFixedPointChartMap p (ψ.action h.val) =
      (fun x:E↦actualSourceCenteredAction ψ p (x,h.val)) := by
    funext x
    unfold centeredFixedPointChartMap actualSourceCenteredAction
      actualSourceCenteredChart actualSourceCenteredInverse
    simp only [extChartAt_coe,extChartAt_coe_symm,modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm,Function.comp_apply,id_eq]
  rwa [he] at hh

/-- The literal complete original subgroup derivative is
multiplicative even without choosing any subgroup atlas or mark. -/
def actualClosedStockStabilizerOperator (ψ:SmoothAction Dɢ G E M) (p:M) :
    ↥(ψ.stabilizer p)→*(E→L[ℝ]E) where
  toFun h := mfderiv Iₘ Iₘ (ψ.action h.val) p
  map_one' := by
    have he : ψ.action 1=id := funext ψ.one
    change (mfderiv Iₘ Iₘ (ψ.action 1) p:E→L[ℝ]E)=(1:E→L[ℝ]E)
    rw [he,mfderiv_id]
    rfl
  map_mul' a b := by
    have he : ψ.action (a.val*b.val)=ψ.action a.val ∘ ψ.action b.val := funext (ψ.mul a.val b.val)
    have hS (g:G) : ContMDiff Iₘ Iₘ ∞ (ψ.action g) :=
      ψ.smooth.comp (contMDiff_const.prodMk contMDiff_id)
    change mfderiv Iₘ Iₘ (ψ.action (a.val*b.val)) p=_
    rw [he,mfderiv_comp p ((hS a.val).mdifferentiableAt (by simp))
      ((hS b.val).mdifferentiableAt (by simp)),show ψ.action b.val p=p from b.property]
    rfl

variable [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]

/-- Lift the actual original-manifold coordinate action to one
common genuine open rectangle about zero times the embedded
full stabilizer. The parameter is the ordinary complex embedding,
not a supplied or artificially extended Lie chart on the subgroup. -/
theorem exists_actualClosedStockStabilizerParameterWindow (ψ:SmoothAction Dɢ G E M) (p:M) :
    ∃(U:Set E)(V:Set P)(F:E×P→E), IsOpen U ∧ (0:E)∈U ∧ IsOpen V ∧
      (∀h:ψ.stabilizer p,actualStockParameterEmbedding h.val∈V) ∧
      ContDiffOn ℝ ∞ F (U×ˢV) ∧
      (∀(x:E)(h:ψ.stabilizer p),F (x,actualStockParameterEmbedding h.val)=
        actualSourceCenteredAction ψ p (x,h.val)) ∧
      ∀h:ψ.stabilizer p,actualAmbientSpatialDerivative F (0,actualStockParameterEmbedding h.val)=
        actualClosedStockStabilizerOperator ψ p h := by
  let X : Set E := {x|x+chartAt E p p∈(chartAt E p).target}
  let Z : Set P := (actualStockParameterNeighborhood (K:=N):Set P)
  let c := actualSourceCenteredChart (E:=E) p
  let i := actualSourceCenteredInverse (E:=E) p
  let r := actualStockParameterRetraction (K:=N)
  let A (q:E×P) : M := ψ.action (r q.2) (i q.1)
  let O : Set (E×P) := X×ˢZ ∩ A⁻¹'(chartAt E p).source
  let F (q:E×P) : E := c (A q)
  have hX : IsOpen X := (chartAt E p).open_target.preimage (continuous_id.add continuous_const)
  have hx0 : (0:E)∈X := by
    change (0:E)+chartAt E p p∈(chartAt E p).target
    rw [zero_add]
    exact (chartAt E p).map_source (mem_chart_source E p)
  have hI : ContMDiffOn Iₘ Iₘ ∞ i X := by
    have h : ContMDiff Iₘ Iₘ ∞ (fun x:E↦x+chartAt E p p) :=
      (contDiff_id.add contDiff_const).contMDiff
    exact (show ContMDiffOn Iₘ Iₘ ∞ (chartAt E p).symm (chartAt E p).target from contMDiffOn_chart_symm)
      |>.comp h.contMDiffOn (fun _ hq↦hq)
  have hAP : ContMDiffOn ((Iₘ).prod Iₚ) Iₘ ∞ A (X×ˢZ) := by
    have hI' : ContMDiffOn ((Iₘ).prod Iₚ) Iₘ ∞ (fun q:E×P↦i q.1) (X×ˢZ) :=
      hI.comp contMDiffOn_fst (fun _ hq↦hq.1)
    have hR : ContMDiffOn ((Iₘ).prod Iₚ) Iɢ ∞ (fun q:E×P↦r q.2) (X×ˢZ) :=
      (actualStockParameterRetraction_contMDiffOn (K:=N)).comp
        contMDiffOn_snd (fun _ hq↦hq.2)
    exact (ψ.smooth.contMDiffOn (s:=(univ:Set (G×M)))).comp (hR.prodMk hI') (fun _ _↦mem_univ _)
  have hO : IsOpen O := hAP.continuousOn.isOpen_inter_preimage
    (hX.prod (actualStockParameterNeighborhood (K:=N)).isOpen) (chartAt E p).open_source
  have hF₀ : ContMDiffOn ((Iₘ).prod Iₚ) Iₘ ∞ F O :=
    (actualSourceCenteredChart_contMDiffOn p).comp (hAP.mono inter_subset_left) (fun _ hq↦hq.2)
  rw [←modelWithCornersSelf_prod,chartedSpaceSelf_prod] at hF₀
  let t (h:ψ.stabilizer p) : P := actualStockParameterEmbedding h.val
  let R := Set.range t
  have hK : IsCompact ((ψ.stabilizer p):Set G) := (actualStockStabilizer_closed ψ p).isCompact
  letI : CompactSpace ↥(ψ.stabilizer p) := isCompact_iff_compactSpace.mp hK
  have ht : Continuous t := actualStockParameterEmbedding_continuous.comp continuous_subtype_val
  have hR : IsCompact R := isCompact_range ht
  have hIncl : (({0}:Set E)×ˢR)⊆O := by
    rintro ⟨x,z⟩ hx
    have hx' : x=0 := hx.1
    obtain ⟨h,rfl⟩ := hx.2
    subst x
    refine ⟨⟨hx0,actualStockParameterEmbedding_mem h.val⟩,?_⟩
    change ψ.action (actualStockParameterRetraction (actualStockParameterEmbedding h.val)) (i 0)∈
      (chartAt E p).source
    rw [actualStockParameterRetraction_at_embedding,show i 0=p from actualSourceCenteredInverse_zero p,
      show ψ.action h.val p=p from h.property]
    exact mem_chart_source E p
  obtain ⟨U,V,hU,hV,h0,hRV,hUV⟩ := generalized_tube_lemma isCompact_singleton hR hO hIncl
  have hZero : (0:E)∈U := h0 (mem_singleton _)
  have hMem (h:ψ.stabilizer p) : t h∈V := hRV ⟨h,rfl⟩
  have hF : ContDiffOn ℝ ∞ F (U×ˢV) := hF₀.contDiffOn.mono hUV
  have hEq (x:E) (h:ψ.stabilizer p) : F (x,t h)=actualSourceCenteredAction ψ p (x,h.val) := by
    change c (ψ.action (actualStockParameterRetraction (actualStockParameterEmbedding h.val)) (i x))=_
    rw [actualStockParameterRetraction_at_embedding]
    rfl
  refine ⟨U,V,F,hU,hZero,hV,hMem,hF,hEq,?_⟩
  intro h
  have hD := actualAmbientSpatialDerivative_hasFDerivAt F hU hV hF hZero (hMem h)
  have he : (fun x:E↦F (x,t h))=(fun x:E↦actualSourceCenteredAction ψ p (x,h.val)) :=
    funext (fun x↦hEq x h)
  rw [he] at hD
  exact hD.fderiv.symm.trans (actualStockCenteredAction_jet_of_actualFixedElement ψ p h).fderiv

#print axioms actualStockStabilizer_closed
#print axioms actualStockCenteredAction_jet_of_actualFixedElement
#print axioms exists_actualClosedStockStabilizerParameterWindow
end CannasHarness.Chapter28ActualClosedStabilizerParameterWindow
