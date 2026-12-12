import CannasHarness.Chapter28ActualSourceActionCoordinateWindow
import CannasHarness.Chapter28ActualStockAmbientHaarAverage

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 17700000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology MeasureTheory MeasureTheory.Measure
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualOriginalStockAmbientLinearization
open CannasHarness.Smooth
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualSourceActionCoordinateWindow
open CannasHarness.Chapter28ActualStockParameterRetraction
open CannasHarness.Chapter28ActualEmbeddedCompactParameterAverage
open CannasHarness.Chapter28ActualStockAmbientHaarAverage

variable {K E M : Type} [Fintype K] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
local notation "T" => (K→Circle)
local notation "P" => (K→ℂ)
local notation "D" => CircleProductModel K
local notation "Iᵀ" => 𝓘(ℝ,D)
local notation "Iₘ" => 𝓘(ℝ,E)
local instance actualStockAtlas : ChartedSpace D T := standardCircleProductChartedSpace K
local instance actualStockLie : LieGroup Iᵀ ∞ T := standardCircleProductLieGroup K

/-- The derivative of the original stock action is itself the
representation. No independently postulated linear action is used. -/
def actualStockOriginalTangentHom (ψ:SmoothAction D T E M) (p:M)
    (hp:∀g:T,ψ.action g p=p) : T→*(E→L[ℝ]E) where
  toFun g := mfderiv Iₘ Iₘ (ψ.action g) p
  map_one' := by
    have he : ψ.action 1=id := funext ψ.one
    rw [he,mfderiv_id]
    rfl
  map_mul' a b := by
    have he : ψ.action (a*b)=ψ.action a ∘ ψ.action b := funext (ψ.mul a b)
    have hS (g:T) : ContMDiff Iₘ Iₘ ∞ (ψ.action g) :=
      ψ.smooth.comp (contMDiff_const.prodMk contMDiff_id)
    rw [he,mfderiv_comp p ((hS a).mdifferentiableAt (by simp))
      ((hS b).mdifferentiableAt (by simp)),hp b]
    rfl

def actualStockOriginalTangentEquiv (ψ:SmoothAction D T E M) (p:M)
    (hp:∀g:T,ψ.action g p=p) (g:T) : E≃L[ℝ]E := by
  let ρ := actualStockOriginalTangentHom ψ p hp
  exact ContinuousLinearEquiv.ofUnit
    { val := ρ g
      inv := ρ g⁻¹
      val_inv := by rw [←map_mul,mul_inv_cancel,map_one]
      inv_val := by rw [←map_mul,inv_mul_cancel,map_one] }

theorem actualStockOriginalTangentEquiv_apply (ψ:SmoothAction D T E M) (p:M)
    (hp:∀g:T,ψ.action g p=p) (g:T) (v:E) :
    actualStockOriginalTangentEquiv ψ p hp g v=actualStockOriginalTangentHom ψ p hp g v := rfl

variable [IsManifold 𝓘(ℝ,E) ∞ M]

/-- The actual derivative representation is smooth in operator norm
by the one ambient complex embedding and the genuine spatial jet.
This route uses no multi-chart averaging or compact atlas assembly. -/
theorem actualStockOriginalTangentHom_contMDiff (ψ:SmoothAction D T E M) (p:M)
    (hp:∀g:T,ψ.action g p=p) :
    ContMDiff Iᵀ 𝓘(ℝ,E→L[ℝ]E) ∞ (actualStockOriginalTangentHom ψ p hp) := by
  let U := actualSourceCenteredWindow ψ p
  let W := actualStockParameterNeighborhood (K:=K)
  let A := actualSourceCenteredAction ψ p
  obtain ⟨F,hF,hVals⟩ := actualStockParameterAmbientLift A (actualSourceCenteredAction_contMDiffOn ψ p)
  have hJet : ContDiffOn ℝ ∞ (actualAmbientSpatialDerivative F) (U×ˢ(W:Set P)) :=
    actualAmbientSpatialDerivative_contDiffOn F (actualSourceCenteredWindow_open ψ p) W.isOpen hF
  let j (g:T) : E×P := (0,actualStockParameterEmbedding g)
  have hj : ContMDiff Iᵀ 𝓘(ℝ,E×P) ∞ j := by
    rw [modelWithCornersSelf_prod,←chartedSpaceSelf_prod]
    exact contMDiff_const.prodMk (standardCircleProduct_complex_coe_contMDiff K)
  have hAll := hJet.contMDiffOn.comp_contMDiff hj (fun g↦⟨actualSourceCenteredWindow_zero ψ p hp,
    actualStockParameterEmbedding_mem g⟩)
  apply hAll.congr
  intro g
  have hN := actualSourceCenteredAction_hasFDerivAt_zero ψ p hp g
  have hF' := actualAmbientSpatialDerivative_hasFDerivAt F (actualSourceCenteredWindow_open ψ p)
    W.isOpen hF (actualSourceCenteredWindow_zero ψ p hp) (actualStockParameterEmbedding_mem g)
  have he : (fun x:E↦F (x,actualStockParameterEmbedding g))=(fun x:E↦A (x,g)) :=
    funext (fun x↦hVals x g)
  rw [he] at hF'
  exact hN.fderiv.symm.trans hF'.fderiv

/-- Original orbit coordinates weighted by the actual derivative
of the same compact action at the actual original point. -/
def actualStockOriginalWeightedCoordinate (ψ:SmoothAction D T E M) (p:M)
    (hp:∀g:T,ψ.action g p=p) (q:E×T) : E :=
  actualStockOriginalTangentHom ψ p hp q.2 (actualSourceCenteredAction ψ p (q.1,q.2⁻¹))

theorem actualStockOriginalWeightedCoordinate_smooth
    (ψ:SmoothAction D T E M) (p:M) (hp:∀g:T,ψ.action g p=p) :
    ContMDiffOn ((Iₘ).prod Iᵀ) Iₘ ∞ (actualStockOriginalWeightedCoordinate ψ p hp)
      (actualSourceCenteredWindow ψ p×ˢ(univ:Set T)) := by
  have hI : ContMDiff ((Iₘ).prod Iᵀ) ((Iₘ).prod Iᵀ) ∞
      (fun q:E×T↦(q.1,q.2⁻¹)) :=
    contMDiff_fst.prodMk ((contMDiff_inv Iᵀ ∞).comp contMDiff_snd)
  let S := actualSourceCenteredWindow ψ p×ˢ(univ:Set T)
  have hA : ContMDiffOn ((Iₘ).prod Iᵀ) Iₘ ∞
      (fun q:E×T↦actualSourceCenteredAction ψ p (q.1,q.2⁻¹)) S :=
    (actualSourceCenteredAction_contMDiffOn ψ p).comp (hI.contMDiffOn (s:=S))
      (fun q (hq:q∈S)↦⟨hq.1,mem_univ _⟩)
  have hρ : ContMDiff ((Iₘ).prod Iᵀ) 𝓘(ℝ,E→L[ℝ]E) ∞
      (fun q:E×T↦actualStockOriginalTangentHom ψ p hp q.2) :=
    (actualStockOriginalTangentHom_contMDiff ψ p hp).comp contMDiff_snd
  exact hρ.contMDiffOn.clm_apply hA

section Haar
local instance nativeStockMeasurable : MeasurableSpace (K→Circle) := borel (K→Circle)
local instance nativeStockBorel : BorelSpace (K→Circle) := ⟨rfl⟩

/-- Literal normalized Haar average, not a supplied equivariant
chart or an average assembled from a chosen atlas. -/
def actualStockOriginalAveragedCoordinate (ψ:SmoothAction D T E M) (p:M)
    (hp:∀g:T,ψ.action g p=p) (x:E) : E :=
  ∫g, actualStockOriginalWeightedCoordinate ψ p hp (x,g) ∂actualStockAmbientProbabilityHaar K

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem actualStockOriginalAveragedCoordinate_zero
    (ψ:SmoothAction D T E M) (p:M) (hp:∀g:T,ψ.action g p=p) :
    actualStockOriginalAveragedCoordinate ψ p hp (0:E)=0 := by
  simp [actualStockOriginalAveragedCoordinate,actualStockOriginalWeightedCoordinate,
    actualSourceCenteredAction_zero ψ p hp]

theorem actualStockOriginalAveragedCoordinate_contDiffOn [CompleteSpace E]
    (ψ:SmoothAction D T E M) (p:M) (hp:∀g:T,ψ.action g p=p) :
    ContDiffOn ℝ ∞ (actualStockOriginalAveragedCoordinate ψ p hp) (actualSourceCenteredWindow ψ p) :=
  actualStockAmbientAverage_contDiffOn (actualStockAmbientProbabilityHaar K)
    (actualStockOriginalWeightedCoordinate ψ p hp) (actualSourceCenteredWindow_open ψ p)
    (actualStockOriginalWeightedCoordinate_smooth ψ p hp)

theorem actualStockOriginalAveragedCoordinate_hasFDerivAt_zero [CompleteSpace E]
    (ψ:SmoothAction D T E M) (p:M) (hp:∀g:T,ψ.action g p=p) :
    HasFDerivAt (actualStockOriginalAveragedCoordinate ψ p hp) (ContinuousLinearMap.id ℝ E) 0 := by
  let ρ := actualStockOriginalTangentHom ψ p hp
  have hR (g:T) : HasFDerivAt (fun x:E↦actualStockOriginalWeightedCoordinate ψ p hp (x,g))
      (ContinuousLinearMap.id ℝ E) 0 := by
    have h := (ρ g).hasFDerivAt.comp 0 (actualSourceCenteredAction_hasFDerivAt_zero ψ p hp g⁻¹)
    have hEq : (ρ g).comp (ρ g⁻¹)=ContinuousLinearMap.id ℝ E := by
      change ρ g*ρ g⁻¹=1
      rw [←map_mul,mul_inv_cancel,map_one]
    change HasFDerivAt (fun x:E↦actualStockOriginalWeightedCoordinate ψ p hp (x,g))
      ((ρ g).comp (ρ g⁻¹)) 0 at h
    rwa [hEq] at h
  have h := actualStockAmbientAverage_hasFDerivAt (actualStockAmbientProbabilityHaar K)
    (actualStockOriginalWeightedCoordinate ψ p hp) (actualSourceCenteredWindow_open ψ p)
    (actualStockOriginalWeightedCoordinate_smooth ψ p hp) (actualSourceCenteredWindow_zero ψ p hp)
    (fun _↦ContinuousLinearMap.id ℝ E) hR
  rwa [integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul] at h

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem actualStockOriginalWeightedCoordinate_translate
    (ψ:SmoothAction D T E M) (p:M) (hp:∀g:T,ψ.action g p=p)
    {x:E} (hx:x∈actualSourceCenteredWindow ψ p) (h g:T) :
    actualStockOriginalWeightedCoordinate ψ p hp (actualSourceCenteredAction ψ p (x,h),h*g)=
      actualStockOriginalTangentEquiv ψ p hp h (actualStockOriginalWeightedCoordinate ψ p hp (x,g)) := by
  unfold actualStockOriginalWeightedCoordinate
  dsimp only
  rw [actualSourceCenteredAction_mul ψ p hx,actualStockOriginalTangentEquiv_apply,map_mul]
  have he : (h*g)⁻¹*h=g⁻¹ := by simp [mul_inv_rev,mul_assoc]
  rw [he]
  rfl

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- Exact ordinary equivariance for the original action, valid for
every parameter on the same actual open source. No claim of an
inverse or signed orbit normalization is part of this lemma. -/
theorem actualStockOriginalAveragedCoordinate_equivariant
    (ψ:SmoothAction D T E M) (p:M) (hp:∀g:T,ψ.action g p=p)
    {x:E} (hx:x∈actualSourceCenteredWindow ψ p) (h:T) :
    actualStockOriginalAveragedCoordinate ψ p hp (actualSourceCenteredAction ψ p (x,h))=
      actualStockOriginalTangentEquiv ψ p hp h (actualStockOriginalAveragedCoordinate ψ p hp x) := by
  unfold actualStockOriginalAveragedCoordinate
  rw [←actualStockAmbientHaar_integral_mul_left _ h]
  simp_rw [actualStockOriginalWeightedCoordinate_translate ψ p hp hx h]
  exact (actualStockOriginalTangentEquiv ψ p hp h).integral_comp_comm _

end Haar

#print axioms actualStockOriginalTangentHom_contMDiff
#print axioms actualStockOriginalAveragedCoordinate_contDiffOn
#print axioms actualStockOriginalAveragedCoordinate_hasFDerivAt_zero
#print axioms actualStockOriginalAveragedCoordinate_equivariant
end CannasHarness.Chapter28ActualOriginalStockAmbientLinearization
