import CannasHarness.Chapter08PointRelativeMoser
import CannasHarness.Chapter08RelativeOpenMoserData
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch08NativeConstantDarbouxChart
open Ch13RawTwoFormPairing Ch08PointRelativeMoser Ch08NativeSymplecticPullback
open Ch08RelativeOpenMoserData Ch09OpenAmbientDerivative
variable {E M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE"=>𝓘(ℝ,E)

/-- Actual native smooth chart, not an assumed Darboux chart. -/
def nativeChart (p : M) : PartialDiffeomorph IE IE M E ∞ where
  toPartialEquiv:=(chartAt E p).toPartialEquiv
  open_source:=(chartAt E p).open_source
  open_target:=(chartAt E p).open_target
  contMDiffOn_toFun:=contMDiffOn_chart
  contMDiffOn_invFun:=contMDiffOn_chart_symm

def chartOpen (p : M) : TopologicalSpace.Opens E:=
  ⟨(nativeChart (E := E) p).target,(nativeChart (E := E) p).open_target⟩
def inverseMap (p : M) : chartOpen (E := E) p→M:=fun y=>(nativeChart (E := E) p).invFun (y:E)

omit [FiniteDimensional ℝ E] in
theorem inverseMap_smooth (p : M) : ContMDiff IE IE ∞ (inverseMap (E := E) p) := by
  intro y
  exact ((nativeChart (E := E) p).symm.contMDiffOn_toFun.contMDiffAt
    ((nativeChart (E := E) p).open_target.mem_nhds y.property)).comp y contMDiff_subtype_val.contMDiffAt

omit [FiniteDimensional ℝ E] in
theorem inverseMap_derivative (p : M) (y : chartOpen (E := E) p) :
    (mfderiv IE IE (inverseMap (E := E) p) y : E→L[ℝ]E)=mfderiv IE IE (nativeChart (E := E) p).invFun (y:E) := by
  have h:=mfderiv_comp y ((nativeChart (E := E) p).symm.mdifferentiableAt (by simp) y.property)
    (subtype_hasMFDerivAt (chartOpen (E := E) p) y).mdifferentiableAt
  rw [subtype_mfderiv] at h
  exact h

omit [FiniteDimensional ℝ E] in
theorem inverseMap_invertible (p : M) (y : chartOpen (E := E) p) :
    (show E→L[ℝ]E from mfderiv IE IE (inverseMap (E := E) p) y).IsInvertible := by
  rw [inverseMap_derivative]
  exact ⟨((nativeChart (E := E) p).symm.isLocalDiffeomorphAt IE IE ∞ y.property).mfderivToContinuousLinearEquiv
    (by simp),rfl⟩

def chartSymplectic (w : SymplecticForm E M) (p : M) : SymplecticForm E (chartOpen (E := E) p):=
  symplecticPullback (inverseMap (E := E) p) (inverseMap_smooth (E := E) p) (inverseMap_invertible (E := E) p) w

/-- The actual pointwise Moser correction, composed back into the
original manifold through the real chart. It constructs a genuine
native local inverse whose original form pullback is CONSTANT. -/
theorem actual_constant_chart (w : SymplecticForm E M) (p : M) :
    ∃ (A : TwoForm E), (∀u,(∀v,A ![u,v]=0)→u=0) ∧
      ∃ r : PartialDiffeomorph IE IE E M ∞,
        (chartAt E p) p∈r.source ∧ r ((chartAt E p) p)=p ∧
        ∀ x∈r.source,Form.pullback (E := E) r w.form x=A := by
  let c:=nativeChart (E := E) p
  let U:=chartOpen (E := E) p
  let z : U:=⟨c p,mem_chart_target E p⟩
  let w₁:=chartSymplectic w p
  let A : TwoForm E:=w₁.form z
  have hnd:∀u,(∀v,A ![u,v]=0)→u=0:=w₁.isSymplectic.2.2 z
  let w₀:=restrict U (constantSymplectic A hnd)
  letI : LocallyCompactSpace U:=Manifold.locallyCompact_of_finiteDimensional IE
  letI : SigmaCompactSpace U:=inferInstance
  have hEq:w₀.form z=w₁.form z:=by rw [restrict_form];rfl
  obtain ⟨θ,hθz,hθFix,hθPB⟩:=actual_point_relative_moser w₀ w₁ z hEq
  have hn:Nonempty U:=⟨z⟩
  let a:=openInclusion (E := E) U hn
  let r:=((a.symm.trans θ).trans a).trans c.symm
  have hval (x : E) (hx:x∈U):((a.invFun x):E)=x:=by
    have hx':x∈a.target:=(openInclusion_target (E := E) U hn).symm ▸ hx
    exact a.toPartialEquiv.right_inv hx'
  have hinv:a.invFun (c p)=z:=Subtype.ext (hval (c p) z.property)
  have hsrc:c p∈r.source:=by
    change ((c p∈a.target ∧ a.invFun (c p)∈θ.source) ∧
      θ (a.invFun (c p))∈(univ : Set U)) ∧ (θ (a.invFun (c p)):E)∈c.target
    refine ⟨⟨⟨(openInclusion_target (E := E) U hn).symm ▸ z.property,?_⟩,mem_univ _⟩,
      (θ (a.invFun (c p))).property⟩
    rw [hinv]
    exact hθz.1
  have hcenter:r (c p)=p:=by
    change c.invFun ((θ (a.invFun (c p)):U):E)=p
    rw [hinv,hθFix]
    exact (chartAt E p).left_inv (mem_chart_source E p)
  refine ⟨A,hnd,r,hsrc,hcenter,?_⟩
  intro x hx
  change ((x∈a.target ∧ a.invFun x∈θ.source) ∧ θ (a.invFun x)∈(univ : Set U)) ∧
    (θ (a.invFun x):E)∈c.target at hx
  have hxU:x∈U:=by
    have h:=hx.1.1.1
    change x∈(openInclusion (E := E) U hn).target at h
    rwa [openInclusion_target] at h
  let u : U:=a.invFun x
  let f:=inverseMap (E := E) p
  let D₀ : E→L[ℝ]E:=mfderiv IE IE a.invFun x
  let D₁ : E→L[ℝ]E:=mfderiv IE IE θ u
  let Df : E→L[ℝ]E:=mfderiv IE IE f (θ u)
  have hD₀:D₀=ContinuousLinearMap.id ℝ E:=openInclusion_inverse_derivative (E := E) U hn x hxU
  have hγ:MDifferentiableAt IE IE a.invFun x:=a.symm.mdifferentiableAt (by simp) hx.1.1.1
  have hθ:MDifferentiableAt IE IE θ u:=θ.mdifferentiableAt (by simp) hx.1.1.2
  have hf:MDifferentiableAt IE IE f (θ u):=(inverseMap_smooth (E := E) p).mdifferentiableAt (by simp)
  have hG:(mfderiv IE IE (θ ∘ a.invFun) x : E→L[ℝ]E)=D₁.comp D₀:=mfderiv_comp x hθ hγ
  have hR:(mfderiv IE IE r x : E→L[ℝ]E)=Df.comp D₁:=by
    have hTot:(mfderiv IE IE r x : E→L[ℝ]E)=Df.comp (mfderiv IE IE (θ ∘ a.invFun) x):=
      mfderiv_comp x hf (hθ.comp x hγ)
    rw [hG,hD₀] at hTot
    exact hTot
  have hPB:=hθPB u hx.1.1.2
  change ((show TwoForm E from w.form (f (θ u))).compContinuousLinearMap Df).compContinuousLinearMap D₁=
    w₀.form u at hPB
  rw [restrict_form] at hPB
  change (show TwoForm E from w.form (f (θ u))).compContinuousLinearMap
    (show E→L[ℝ]E from mfderiv IE IE r x)=A
  rw [hR]
  convert hPB using 1
  · apply ContinuousAlternatingMap.ext
    intro vs
    rfl
  · rfl

#print axioms nativeChart
#print axioms inverseMap_smooth
#print axioms inverseMap_derivative
#print axioms inverseMap_invertible
#print axioms actual_constant_chart
end CannasHarness.Smooth.Ch08NativeConstantDarbouxChart
