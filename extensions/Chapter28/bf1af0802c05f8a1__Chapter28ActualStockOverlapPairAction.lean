import CannasHarness.Chapter28ActualStockGlobalAxisPhase

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 13000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualStockOverlapPairAction
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27IntegerSubtorus
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualBookMarkedMomentCoframe
open CannasHarness.Chapter28ActualBookComparisonFromOriginalAffineCharts
open CannasHarness.Chapter28ActualSignedChartAffineEntry
open CannasHarness.Chapter28ActualNativeMarkedTransitionTransport
open CannasHarness.Chapter28ActualStockAffineOverlapSelectedAxis
open CannasHarness.Chapter28ActualStockAxisPhaseDensity
open CannasHarness.Chapter28ActualStockGlobalAxisPhase

variable {I J:Type} [Fintype I] [Fintype J]
local notation "L" => (J→Circle)
local notation "D" => CircleProductModel J
local notation "F" => (J→ℝ)
local notation "W" => (I→Complex)
local notation "C" => (I→Circle)
local notation "P" => (L×C)
local notation "X" => (L×(F×W))
local notation "Dₓ" => (D×(F×W))
local notation "Iₓ" => 𝓘(ℝ,Dₓ)
local notation "Iᴸ" => 𝓘(ℝ,D)
local notation "Dᶜ" => CircleProductModel I
local notation "Iᶜ" => 𝓘(ℝ,Dᶜ)
local notation "Iᴾ" => (Iᴸ.prod Iᶜ)
local instance angleAtlas : ChartedSpace D L := standardCircleProductChartedSpace J
local instance activeAtlas : ChartedSpace Dᶜ C := standardCircleProductChartedSpace I
local instance pairAtlas : ChartedSpace (D×Dᶜ) P := prodChartedSpace D L Dᶜ C
local instance stockAtlas : ChartedSpace Dₓ X := prodChartedSpace D L (F×W) (F×W)

omit [Fintype I] [Fintype J] in
/-- Both true factors of the fixed marked stock torus act at once:
the free factor on the native angle, and the full active factor
coordinatewise on the original complex slice. -/
def actualStockOverlapPairAction (a:P) (x:X) : X :=
  (a.1*x.1,x.2.1,fun i↦(a.2 i:Complex)*x.2.2 i)

omit [Fintype I] [Fintype J] in
theorem actualStockOverlapPairAction_one (x:X) :
    actualStockOverlapPairAction (1:P) x=x := by
  refine Prod.ext (one_mul _) (Prod.ext rfl (funext ?_))
  intro i
  change (1:Complex)*x.2.2 i=x.2.2 i
  exact one_mul _

omit [Fintype I] [Fintype J] in
theorem actualStockOverlapPairAction_mul (a b:P) (x:X) :
    actualStockOverlapPairAction (a*b) x=
      actualStockOverlapPairAction a (actualStockOverlapPairAction b x) := by
  refine Prod.ext (mul_assoc _ _ _) (Prod.ext rfl (funext ?_))
  intro i
  change (↑(a.2 i*b.2 i):Complex)*x.2.2 i=
    (a.2 i:Complex)*((b.2 i:Complex)*x.2.2 i)
  rw [Circle.coe_mul,mul_assoc]

omit [Fintype I] [Fintype J] in
theorem actualStockOverlapPairAction_continuous (a:P) :
    Continuous (actualStockOverlapPairAction a) := by
  apply (continuous_const.mul continuous_fst).prodMk
  apply (continuous_fst.comp continuous_snd).prodMk
  apply continuous_pi
  intro i
  exact continuous_const.mul ((continuous_apply i).comp (continuous_snd.comp continuous_snd))

variable {N:Type} [Fintype N]
local notation "Dɢ" => CircleProductModel N
local notation "Iɢ" => 𝓘(ℝ,Dɢ)
local notation "G" => (N→Circle)
local notation "V" => (Dɢ→L[ℝ]ℝ)
local instance ambientAtlas : ChartedSpace Dɢ G := standardCircleProductChartedSpace N
local instance ambientLie : LieGroup Iɢ ∞ G := standardCircleProductLieGroup N

/-- The same actual free and active integer monomials in the
original stock group. This is a group map, not an unmarked copy of
the angles. -/
def actualStockOverlapPairMark (B:Basis (I⊕J) ℤ (N→ℤ)) : P→*G where
  toFun a := actualBookStockFreeMonomial B a.1 * integerTorusHom (fun n i↦B (Sum.inl i) n) a.2
  map_one' := by
    change (actualBookStockFreeMonomial B) (1:L) *
      (integerTorusHom (fun n i↦B (Sum.inl i) n)) (1:C)=1
    simp only [map_one,one_mul]
  map_mul' a b := by
    change (actualBookStockFreeMonomial B (a.1*b.1))*
        (integerTorusHom (fun n i↦B (Sum.inl i) n) (a.2*b.2))=_
    rw [map_mul,map_mul]
    exact mul_mul_mul_comm _ _ _ _

theorem actualStockOverlapPairMark_smooth (B:Basis (I⊕J) ℤ (N→ℤ)) :
    ContMDiff Iᴾ Iɢ ∞ (actualStockOverlapPairMark B) := by
  exact ((actualBookStockFreeMonomial_smooth B).comp contMDiff_fst).mul
    ((integerTorusHom_smooth (fun n i↦B (Sum.inl i) n)).comp contMDiff_snd)

variable {E M E' M':Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace M'] [ChartedSpace E' M']
local notation "Iₘ" => 𝓘(ℝ,E)
local notation "Iₘ'" => 𝓘(ℝ,E')

/-- The actual affine chart intertwines BOTH factors with the same
original stock torus action. The active factor is literally the
marked full stabilizer, using its given character equivalence. -/
theorem actualStockAffineChart_pairAction
    (ψ:SmoothAction Dɢ G E M) (μ:M→V)
    (B:Basis (I⊕J) ℤ (N→ℤ)) (R:Basis (I⊕J) ℝ (N→ℝ))
    (H:Subgroup G) (χ:H≃*C)
    (hMark:∀t:C,(χ.symm t).val=integerTorusHom (fun n i↦B (Sum.inl i) n) t)
    (A:ActualStockMixedAffineChart F B R H (actualFullStockCharacterRepresentation I H χ.toMonoidHom)
      (ContinuousLinearEquiv.refl ℝ W) (Equiv.refl I) 1 ψ μ)
    (a:P) (x:X) (hx:x∈A.nativeChart.source) :
    let T := actualStockOverlapPairAction a
    T x∈A.nativeChart.source ∧
      A.nativeChart (T x)=ψ.action (actualStockOverlapPairMark B a) (A.nativeChart x) := by
  let h := χ.symm a.2
  have hP : (actualFullStockCharacterRepresentation I H χ.toMonoidHom h) x.2.2=
      (fun i↦(a.2 i:Complex)*x.2.2 i) := by
    funext i
    rw [actualFullStockCharacterRepresentation_apply]
    change (χ (χ.symm a.2) i:Complex)*x.2.2 i=(a.2 i:Complex)*x.2.2 i
    rw [χ.apply_symm_apply]
  have hs := A.stable a.1 h x hx
  have he := A.equivariant a.1 h x hx
  rw [hP] at hs he
  refine ⟨hs,?_⟩
  exact he.trans (congrArg (fun g:G↦ψ.action g (A.nativeChart x))
    (congrArg (fun g:G↦actualBookStockFreeMonomial B a.1*g) (hMark a.2)))

/-- The actual comparison of the two original chart maps induces
the full simultaneous stock action on its own true, invariant,
pairwise overlap. -/
theorem actualStockAffineOverlap_pairAction
    (ψ:SmoothAction Dɢ G E M) (μ:M→V) (ψ':SmoothAction Dɢ G E' M') (μ':M'→V)
    (B:Basis (I⊕J) ℤ (N→ℤ)) (R:Basis (I⊕J) ℝ (N→ℝ))
    (H:Subgroup G) (χ:H≃*C)
    (hMark:∀t:C,(χ.symm t).val=integerTorusHom (fun n i↦B (Sum.inl i) n) t)
    (A:ActualStockMixedAffineChart F B R H (actualFullStockCharacterRepresentation I H χ.toMonoidHom)
      (ContinuousLinearEquiv.refl ℝ W) (Equiv.refl I) 1 ψ μ)
    (A':ActualStockMixedAffineChart F B R H (actualFullStockCharacterRepresentation I H χ.toMonoidHom)
      (ContinuousLinearEquiv.refl ℝ W) (Equiv.refl I) 1 ψ' μ')
    (b:PartialDiffeomorph Iₘ Iₘ' M M' ∞)
    (hb:∀g:G,∀q∈b.source,ψ.action g q∈b.source ∧ b (ψ.action g q)=ψ'.action g (b q))
    (a:P) (x:X) :
    let δ := actualNativeMarkedTransition A.nativeChart b A'.nativeChart
    let T := actualStockOverlapPairAction a
    x∈δ.source→T x∈δ.source ∧ δ (T x)=T (δ x) := by
  intro δ T hx
  obtain ⟨h₀,h₁,h₂⟩ := (actualNativeMarkedTransition_source A.nativeChart b A'.nativeChart x).mp hx
  let y := δ x
  let g := actualStockOverlapPairMark B a
  have hy : y∈A'.nativeChart.source := A'.nativeChart.map_target h₂
  have hv : A'.nativeChart y=b (A.nativeChart x) := A'.nativeChart.right_inv h₂
  obtain ⟨hT,hx'⟩ := actualStockAffineChart_pairAction ψ μ B R H χ hMark A a x h₀
  obtain ⟨hb',he⟩ := hb g (A.nativeChart x) h₁
  obtain ⟨hy',he'⟩ := actualStockAffineChart_pairAction ψ' μ' B R H χ hMark A' a y hy
  have hEq : b (A.nativeChart (T x))=A'.nativeChart (T y) := by rw [hx',he,he',hv]
  refine ⟨(actualNativeMarkedTransition_source A.nativeChart b A'.nativeChart (T x)).mpr
    ⟨hT,hx'.symm ▸ hb',?_⟩,?_⟩
  · rw [hEq]
    exact A'.nativeChart.map_source hy'
  · change A'.nativeChart.symm (b (A.nativeChart (T x)))=T y
    rw [hEq]
    exact A'.nativeChart.left_inv hy'

section Phases
variable [DecidableEq I]

omit [Fintype I] [Fintype J] in
theorem actualStockOverlapPairAction_single (i:I) (a:Circle) (x:X) :
    actualStockOverlapPairAction (1,actualStockSinglePhase i a) x=actualStockSingleRotate i a x :=
  Prod.ext (one_mul _) rfl

/-- Full-angle and all-weights invariance of one actual normalized
phase, simultaneously and through its own zero. The same phase at
nonzero points determines the zero value. -/
theorem actualStockAxisPhase_pairInvariant
    (δ:PartialDiffeomorph Iₓ Iₓ X X ∞) (i:I) (p:X→Complex)
    (hp:ActualStockAxisPhaseOn δ i δ.source p) (a:P)
    (hEq:∀x∈δ.source,actualStockOverlapPairAction a x∈δ.source ∧
      δ (actualStockOverlapPairAction a x)=actualStockOverlapPairAction a (δ x)) :
    EqOn (p∘actualStockOverlapPairAction a) p δ.source := by
  let T := actualStockOverlapPairAction a
  let k : Complex := a.2 i
  have hT : MapsTo T δ.source δ.source := fun x hx↦(hEq x hx).1
  have hpT := hp.1.continuousOn.comp (actualStockOverlapPairAction_continuous a).continuousOn hT
  refine actualStockAxisFactor_unique i δ.open_source (fun x:X↦(δ x).2.2 i) (p∘T) p
    hpT hp.1.continuousOn ?_ (fun x hx↦(hp.2 x hx).2)
  intro x hx
  have he : (δ (T x)).2.2 i=k*(δ x).2.2 i := congrArg (fun x:X↦x.2.2 i) (hEq x hx).2
  have hf : (δ (T x)).2.2 i=(k*x.2.2 i)*p (T x) := (hp.2 (T x) (hT hx)).2
  exact mul_left_cancel₀ (Circle.coe_ne_zero (a.2 i)) (he.symm.trans (hf.trans (mul_assoc _ _ _)))
end Phases

#print axioms actualStockOverlapPairAction_mul
#print axioms actualStockOverlapPairMark_smooth
#print axioms actualStockAffineChart_pairAction
#print axioms actualStockAffineOverlap_pairAction
#print axioms actualStockAxisPhase_pairInvariant
end CannasHarness.Chapter28ActualStockOverlapPairAction
