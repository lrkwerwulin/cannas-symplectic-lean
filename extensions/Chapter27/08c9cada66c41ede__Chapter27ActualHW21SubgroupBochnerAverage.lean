import CannasHarness.Chapter27ActualHW21SubgroupHaarParameterJet

/-!
# Original-coordinate Bochner average for an actual compact subgroup

The center need not be fixed by the ambient torus. No smooth structure
on the compact subgroup is used: all smoothness is in the actual
ambient torus and one original chart, restricted to a product window.
-/

set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option maxHeartbeats 7500000
set_option synthInstance.maxHeartbeats 85000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology Bundle MeasureTheory
open scoped Manifold ContDiff

namespace CannasHarness.Smooth.Ch27HW21ArbitraryFixed
open Ch27HW21InvariantMetric
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualSourceActionCoordinateWindow
open CannasHarness.Chapter28ActualStockParameterRetraction
open CannasHarness.Chapter28ActualEmbeddedCompactParameterAverage
open CannasHarness.NativeHaarWeightedDerivative

variable {K E M : Type} [Fintype K] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
local notation "T" => (K → Circle)
local notation "D" => CircleProductModel K
local notation "P" => (K → ℂ)
local notation "IE" => 𝓘(ℝ,E)
local notation "IT" => 𝓘(ℝ,D)
local instance hw21BAtlas : ChartedSpace D T := standardCircleProductChartedSpace K
local instance hw21BManifold : IsManifold IT ∞ T := standardCircleProductIsManifold K
local instance hw21BLie : LieGroup IT ∞ T := standardCircleProductLieGroup K

/-- The actual common invariant part of the original centered chart. -/
def hw21SubgroupCenteredCore (ψ : SmoothAction D T E M) (G : Subgroup T) (p : M) : Set E :=
  hw21CenteredDomain p ∩ actualSourceCenteredInverse p ⁻¹'
    hw21SubgroupWindowCore ψ G (chartAt E p).source

theorem hw21SubgroupCenteredCore_isOpen (ψ : SmoothAction D T E M) (G : Subgroup T)
    (hG : IsCompact (G : Set T)) (p : M) : IsOpen (hw21SubgroupCenteredCore ψ G p) := by
  have hi : ContinuousOn (actualSourceCenteredInverse (E := E) p) (hw21CenteredDomain p) :=
    (chartAt E p).continuousOn_symm.comp (continuous_id.add continuous_const).continuousOn (fun _ h => h)
  exact hi.isOpen_inter_preimage (hw21CenteredDomain_open p)
    (hw21SubgroupWindowCore_isOpen ψ G hG (chartAt E p).open_source)

theorem hw21SubgroupCenteredCore_zero (ψ : SmoothAction D T E M) (G : Subgroup T)
    (p : M) (hp : p ∈ hw21SubgroupFix ψ G) : (0:E) ∈ hw21SubgroupCenteredCore ψ G p := by
  constructor
  · change (0:E) + chartAt E p p ∈ (chartAt E p).target
    rw [zero_add]
    exact (chartAt E p).map_source (mem_chart_source E p)
  · change actualSourceCenteredInverse p (0:E) ∈ hw21SubgroupWindowCore ψ G (chartAt E p).source
    rw [actualSourceCenteredInverse_zero]
    intro g
    rw [hp g]
    exact mem_chart_source E p

theorem hw21SubgroupCenteredAction_mul (ψ : SmoothAction D T E M) (G : Subgroup T)
    (p : M) {x : E} (hx : x ∈ hw21SubgroupCenteredCore ψ G p) (a b : G) :
    actualSourceCenteredAction ψ p (actualSourceCenteredAction ψ p (x,b.val),a.val) =
      actualSourceCenteredAction ψ p (x,(a*b).val) := by
  have h : ψ.action b (actualSourceCenteredInverse p x) ∈ (chartAt E p).source := hx.2 b
  unfold actualSourceCenteredAction
  dsimp only
  rw [actualSourceCenteredInverse_chart p h]
  exact (congrArg (actualSourceCenteredChart (E := E) p)
    (ψ.mul a.val b.val (actualSourceCenteredInverse p x))).symm

/-- Infinitesimal normalization is the true native derivative for each
parameter which actually fixes p, not conditional on all of T fixing p. -/
theorem hw21OriginalFixedElement_hasFDerivAt_zero (ψ : SmoothAction D T E M) (p : M)
    (g : T) (hp : ψ.action g p = p) :
    HasFDerivAt (fun x : E => actualSourceCenteredAction ψ p (x,g))
      (mfderiv IE IE (ψ.action g) p : E →L[ℝ] E) 0 := by
  let L : E →L[ℝ] E := mfderiv IE IE (ψ.action g) p
  have h : HasFDerivAt (centeredFixedPointChartMap p (ψ.action g)) L (0:E) :=
    centeredFixedPointChart_hasFDerivAt («D» := L) hp
      ((hw21ActionElement_smooth ψ g).mdifferentiableAt (x := p) (by simp)).hasMFDerivAt
  change HasFDerivAt (fun x : E => actualSourceCenteredAction ψ p (x,g)) L 0
  have he : centeredFixedPointChartMap p (ψ.action g) =
      (fun x : E => actualSourceCenteredAction ψ p (x,g)) := by
    funext x
    unfold centeredFixedPointChartMap actualSourceCenteredAction actualSourceCenteredChart actualSourceCenteredInverse
    simp only [extChartAt_coe,extChartAt_coe_symm,modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm,Function.comp_apply,id_eq]
  rwa [he] at h

/-- Actual native derivatives restricted to the fixed base fiber, for
members of the given subgroup only. -/
def hw21SubgroupDerivativeHom (ψ : SmoothAction D T E M) (G : Subgroup T) (p : M)
    (hp : p ∈ hw21SubgroupFix ψ G) : G →* (E →L[ℝ] E) where
  toFun g := mfderiv IE IE (ψ.action g) p
  map_one' := by
    change (show E →L[ℝ] E from mfderiv IE IE (ψ.action 1) p) = (1 : E →L[ℝ] E)
    have h : ψ.action 1 = id := funext ψ.one
    rw [h,mfderiv_id]
    rfl
  map_mul' a b := by
    apply ContinuousLinearMap.ext
    intro v
    change mfderiv IE IE (ψ.action (a.val*b.val)) p v =
      (show E →L[ℝ] E from mfderiv IE IE (ψ.action a) p)
        ((show E →L[ℝ] E from mfderiv IE IE (ψ.action b) p) v)
    rw [hw21ActionDerivative_mul ψ a.val b.val p v]
    have e := hp b
    have he : (show E →L[ℝ] E from mfderiv IE IE (ψ.action a) (ψ.action b p)) =
      (show E →L[ℝ] E from mfderiv IE IE (ψ.action a) p) := by rw [e]
    exact DFunLike.congr_fun he _

def hw21SubgroupDerivativeEquiv (ψ : SmoothAction D T E M) (G : Subgroup T) (p : M)
    (hp : p ∈ hw21SubgroupFix ψ G) (g : G) : E ≃L[ℝ] E := by
  let ρ := hw21SubgroupDerivativeHom ψ G p hp
  exact ContinuousLinearEquiv.ofUnit {
    val := ρ g
    inv := ρ g⁻¹
    val_inv := by rw [←map_mul,mul_inv_cancel,map_one]
    inv_val := by rw [←map_mul,inv_mul_cancel,map_one] }

variable [IsManifold 𝓘(ℝ,E) ∞ M] [CompleteSpace E]

/-- A real, normalized, equivariant Bochner average germ for the genuine
original action restricted to a compact subgroup. Its derivative is
literally the identity, not a supplied nonsingularity witness. -/
theorem hw21ActualSubgroupBochnerAverage (ψ : SmoothAction D T E M) (G : Subgroup T)
    (hG : IsCompact (G : Set T)) (p : M) (hp : p ∈ hw21SubgroupFix ψ G) :
    ∃ (U : Set E) (B : E → E), IsOpen U ∧ (0:E) ∈ U ∧ ContDiffOn ℝ ∞ B U ∧
      B 0 = 0 ∧ HasFDerivAt B (ContinuousLinearMap.id ℝ E) 0 ∧
      ∀ x ∈ hw21SubgroupCenteredCore ψ G p, ∀ g : G,
        B (actualSourceCenteredAction ψ p (x,g.val)) = hw21SubgroupDerivativeHom ψ G p hp g (B x) := by
  letI : CompactSpace G := isCompact_iff_compactSpace.mp hG
  letI : MeasurableSpace G := borel G
  letI : BorelSpace G := ⟨rfl⟩
  let C := actualSourceCenteredAction ψ p
  let R := hw21SubgroupDerivativeHom ψ G p hp
  obtain ⟨U,V,hU,hU0,hV,hGV,hUV⟩ := hw21Subgroup_bilateral_parameter_window ψ G hG p hp
  have hC : ContMDiffOn ((IE).prod IT) IE ∞ C (U ×ˢ V) :=
    (hw21AmbientCoordinateAction_smooth ψ p).mono (fun q hq => (hUV hq).1)
  obtain ⟨W,hW,hEmbW,F,hF,hFEq⟩ := hw21ActualParameterWindowLift C hV hC
  let j (t : T) : E × P := (0,actualStockParameterEmbedding t)
  let ρ (t : T) : E →L[ℝ] E := actualAmbientSpatialDerivative F (j t)
  have hj : ContMDiff IT 𝓘(ℝ,E×P) ∞ j := by
    rw [modelWithCornersSelf_prod,←chartedSpaceSelf_prod]
    exact contMDiff_const.prodMk (standardCircleProduct_complex_coe_contMDiff K)
  have hρ : ContMDiffOn IT 𝓘(ℝ,E →L[ℝ] E) ∞ ρ V :=
    (actualAmbientSpatialDerivative_contDiffOn F hU hW hF).contMDiffOn.comp hj.contMDiffOn
      (fun t ht => ⟨hU0,hEmbW t ht⟩)
  have hρR (g : G) : ρ g = R g := by
    have hD := actualAmbientSpatialDerivative_hasFDerivAt F hU hW hF hU0 (hEmbW g (hGV g.property))
    have he : (fun x : E => F (x,actualStockParameterEmbedding g.val)) =
        (fun x : E => C (x,g.val)) := funext (fun x => hFEq x g.val)
    rw [he] at hD
    exact hD.fderiv.symm.trans (hw21OriginalFixedElement_hasFDerivAt_zero ψ p g (hp g)).fderiv
  let A (q : E × T) : E := ρ q.2 (C (q.1,q.2⁻¹))
  have hInv : ContMDiff ((IE).prod IT) ((IE).prod IT) ∞ (fun q : E × T => (q.1,q.2⁻¹)) :=
    contMDiff_fst.prodMk ((contMDiff_inv IT ∞).comp contMDiff_snd)
  have hCi : ContMDiffOn ((IE).prod IT) IE ∞ (fun q : E × T => C (q.1,q.2⁻¹)) (U ×ˢ V) :=
    (hw21AmbientCoordinateAction_smooth ψ p).comp hInv.contMDiffOn (fun q hq => (hUV hq).2)
  have hρ' : ContMDiffOn ((IE).prod IT) 𝓘(ℝ,E →L[ℝ] E) ∞ (fun q : E × T => ρ q.2) (U ×ˢ V) :=
    hρ.comp contMDiffOn_snd (fun q hq => hq.2)
  have hA : ContMDiffOn ((IE).prod IT) IE ∞ A (U ×ˢ V) := hρ'.clm_apply hCi
  let B (x : E) := ∫ g : G, A (x,g.val) ∂hw21ActualSubgroupHaar G
  have hSmooth : ContDiffOn ℝ ∞ B U := hw21SubgroupAverage_contDiffOn G A hU hV hGV hA
  have hJ (g : G) : HasFDerivAt (fun x : E => A (x,g.val)) (ContinuousLinearMap.id ℝ E) 0 := by
    have hh := (ρ g).hasFDerivAt.comp (0:E)
      (hw21OriginalFixedElement_hasFDerivAt_zero ψ p g.val⁻¹ (hp g⁻¹))
    have hg' : (ρ g).comp (R g⁻¹) = ContinuousLinearMap.id ℝ E := by
      change ρ g * R g⁻¹ = 1
      rw [hρR g,←map_mul,mul_inv_cancel,map_one]
    change HasFDerivAt (fun x : E => A (x,g.val)) ((ρ g).comp (R g⁻¹)) 0 at hh
    rwa [hg'] at hh
  have hJet : HasFDerivAt B (ContinuousLinearMap.id ℝ E) 0 :=
    hw21SubgroupAverage_identityJet G A hU hV hGV hA hU0 hJ
  have h0 : B 0 = 0 := by
    have hA0 (g : G) : A (0,g.val) = 0 := by
      change ρ g (actualSourceCenteredAction ψ p (0,g.val⁻¹)) = 0
      have he : ψ.action g.val⁻¹ p = p := hp g⁻¹
      unfold actualSourceCenteredAction actualSourceCenteredChart
      rw [actualSourceCenteredInverse_zero,he,sub_self,map_zero]
    calc
      B 0 = ∫ g : G, (0:E) ∂hw21ActualSubgroupHaar G :=
        integral_congr_ae (Eventually.of_forall hA0)
      _ = 0 := integral_zero _ _
  refine ⟨U,B,hU,hU0,hSmooth,h0,hJet,?_⟩
  intro x hx h
  let e := hw21SubgroupDerivativeEquiv ψ G p hp h
  have hTranslate (g : G) : A (C (x,h.val),(h*g).val) = e (A (x,g.val)) := by
    change ρ (h*g : G).val (C (C (x,h.val),((h*g : G).val)⁻¹)) =
      R h (ρ g (C (x,g.val⁻¹)))
    rw [hρR (h*g),hρR g]
    have he : (((h*g : G).val)⁻¹ * h.val) = g.val⁻¹ := by
      simp [mul_inv_rev,mul_assoc]
    have hm := hw21SubgroupCenteredAction_mul ψ G p hx (h*g)⁻¹ h
    change C (C (x,h.val),((h*g : G).val)⁻¹) =
      C (x,((h*g : G).val)⁻¹ * h.val) at hm
    rw [hm,he,map_mul]
    rfl
  change (∫ g : G, A (C (x,h.val),g.val) ∂hw21ActualSubgroupHaar G) =
      e (∫ g : G, A (x,g.val) ∂hw21ActualSubgroupHaar G)
  rw [←hw21ActualSubgroupHaar_translate G (fun g => A (C (x,h.val),g.val)) h]
  simp_rw [hTranslate]
  exact e.integral_comp_comm _

#print axioms hw21SubgroupCenteredCore_isOpen
#print axioms hw21SubgroupCenteredCore_zero
#print axioms hw21OriginalFixedElement_hasFDerivAt_zero
#print axioms hw21SubgroupDerivativeHom
#print axioms hw21ActualSubgroupBochnerAverage
end CannasHarness.Smooth.Ch27HW21ArbitraryFixed
