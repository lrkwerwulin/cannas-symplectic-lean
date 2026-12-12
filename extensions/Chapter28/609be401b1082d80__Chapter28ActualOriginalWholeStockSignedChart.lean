import CannasHarness.Chapter28ActualNativeTransverseCoordinateLift

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 16000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function
open scoped Manifold ContDiff
namespace CannasHarness.Chapter28ActualOriginalWholeStockSignedChart
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Smooth.Ch27IntegerSubtorus
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualStockAxisGeometry
open CannasHarness.Chapter28ActualStockPeriodExponentialJet
open CannasHarness.Chapter28ActualMomentRestrictionAlongTorus
open CannasHarness.Chapter28ActualOriginalStockMomentCoordinates
open CannasHarness.Chapter28ActualNativeTransverseCoordinateLift

variable {N J K Y E M:Type} [Fintype N] [Fintype J] [Fintype K] [DecidableEq K]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "W" => (K→ℂ)
local notation "V" => Y×W
local notation "V'" => (J→ℝ)×W
local notation "G" => (N→Circle)
local notation "D" => CircleProductModel N
local notation "L" => (J→Circle)
local notation "Dₗ" => CircleProductModel J
local notation "C" => (K→Circle)
local notation "X" => (L×V)
local notation "X'" => (L×V')
local notation "Iₗ" => 𝓘(ℝ,Dₗ)
local notation "I𝒱" => 𝓘(ℝ,V)
local notation "Iₘ" => 𝓘(ℝ,E)
local notation "Iₓ" => 𝓘(ℝ,Dₗ×V)
local notation "Iₓ'" => 𝓘(ℝ,Dₗ×V')
local notation "R" => actualStockTransverseRotation Y
local notation "R'" => actualStockTransverseRotation (J→ℝ)
local notation "eₐ" => actualStockMomentAxisInclude (Y:=Y)
local instance nativeStockPhaseAtlas : ChartedSpace D G := standardCircleProductChartedSpace N
local instance nativeFreePhaseAtlas : ChartedSpace Dₗ L := standardCircleProductChartedSpace J
local instance sourceMixed : ChartedSpace (Dₗ×V) X := prodChartedSpace Dₗ L V V
local instance targetMixed : ChartedSpace (Dₗ×V') X' := prodChartedSpace Dₗ L V' V'

/-- The actual original raw Bochner/product tube can be normalized
to a whole genuine signed native stock chart, without assuming any
quadratic/affine formula on its input. Actual original group and
moment are unchanged, as is the entire zero-orbit chart. The two
center bilinear conditions are on the raw chart's native derivative. -/
theorem exists_actualOriginalWholeStockSignedChart
    (ψ:SmoothAction D G E M) (η:SymplecticForm E M) (hη:ψ.IsSymplectic η)
    (μ:M→D→L[ℝ]ℝ) (hμ:IsMomentMap ψ η μ)
    (B:N→K→ℤ) (ξ:J→D) (r:L→*G)
    (e₀:PartialDiffeomorph Iₓ Iₘ X M ∞)
    (hAxis:∀ l:L,(l,(0:V))∈e₀.source)
    (hAct:∀(l:L)(h:C)(x:X),x∈e₀.source→
      (l*x.1,R h x.2)∈e₀.source ∧ e₀ (l*x.1,R h x.2)=
        ψ.action (r l*integerTorusHom B h) (e₀ x))
    (P:Y≃L[ℝ](J→ℝ))
    (hFree:∀(y:Y)(j:J),
      let d : (Dₗ×V)→L[ℝ]E := mfderiv Iₓ Iₘ (e₀:X→M) (1,0)
      Form.eval₂ η.form (e₀ (1,0)) (ψ.fundamental (ξ j) (e₀ (1,0))) (d (0,(y,0)))=P y j)
    (hPos:∀i:K,
      let d : (Dₗ×V)→L[ℝ]E := mfderiv Iₓ Iₘ (e₀:X→M) (1,0)
      0<Form.eval₂ η.form (e₀ (1,0)) (d (0,eₐ i 1)) (d (0,eₐ i Complex.I))) :
    ∃ U:Set V',IsOpen U ∧ (0:V')∈U ∧ ∃ e:PartialDiffeomorph Iₓ' Iₘ X' M ∞,
      e.source=(univ:Set L)×ˢ U ∧ e.target⊆e₀.target ∧
      (∀ l:L,e (l,0)=e₀ (l,0)) ∧
      (∀(l:L)(h:C)(x:X'),x∈e.source→
        (l*x.1,R' h x.2)∈e.source ∧ e (l*x.1,R' h x.2)=ψ.action (r l*integerTorusHom B h) (e x)) ∧
      ∀ x∈e.source,
        (∀ j:J,μ (e x) (ξ j)=μ (e₀ (1,0)) (ξ j)+x.2.1 j) ∧
        ∀ i:K,let v := actualStockPeriodExponentialJet (realIntegerLatticePoint (fun n↦B n i))
             μ (e x) v=μ (e₀ (1,0)) v-Complex.normSq (x.2.2 i) := by
  let j₀ : V→X := fun x↦(1,x)
  let U : Set V := j₀ ⁻¹' e₀.source
  let f : V→M := e₀ ∘ j₀
  let eJet : (Dₗ×V)→L[ℝ]E := mfderiv Iₓ Iₘ (e₀:X→M) (1,0)
  have hj : ContMDiff I𝒱 Iₓ ∞ j₀ := by
    rw [modelWithCornersSelf_prod (E:=Dₗ) (F:=V)]
    have ht : ContMDiff I𝒱 Iₗ ∞ (fun _ : V↦(1:L)) := contMDiff_const
    have hi : ContMDiff I𝒱 I𝒱 ∞ (fun x:V↦x) := contMDiff_id
    exact ht.prodMk hi
  have hU : IsOpen U := e₀.open_source.preimage hj.continuous
  have h0 : (0:V)∈U := hAxis 1
  have hf : ContMDiffOn I𝒱 Iₘ ∞ f U :=
    e₀.contMDiffOn_toFun.comp hj.contMDiffOn (fun _ h↦h)
  have hR1 (x:V) : R (1:C) x=x := by
    apply Prod.ext
    · rfl
    · funext i
      simp
  have walk (l:L) (x:V) (hx:x∈U) :
      (l,x)∈e₀.source ∧ e₀ (l,x)=ψ.action (r l) (f x) := by
    have h := hAct l 1 (1,x) hx
    change (l,x)∈e₀.source ∧ e₀ (l,x)=ψ.action (r l) (e₀ (1,x))
    simpa only [mul_one,hR1,map_one] using h
  have hSt (c:C) (x:V) (hx:x∈U) : R c x∈U := by
    have h := (hAct 1 c (1,x) hx).1
    change (1,R c x)∈e₀.source
    simpa only [mul_one] using h
  have hEq (c:C) (x:V) (hx:x∈U) : f (R c x)=ψ.action (integerTorusHom B c) (f x) := by
    have h := (hAct 1 c (1,x) hx).2
    change e₀ (1,R c x)=ψ.action (integerTorusHom B c) (e₀ (1,x))
    simpa only [mul_one,map_one,one_mul] using h
  have hD : (mfderiv I𝒱 Iₘ f 0:V→L[ℝ]E)=eJet.comp (ContinuousLinearMap.inr ℝ Dₗ V) := by
    have hJ : HasMFDerivAt I𝒱 Iₓ j₀ 0 (ContinuousLinearMap.inr ℝ Dₗ V) :=
      actualNativeTransverseFixedAngle_hasMFDerivAt (1:L) (0:V)
    have hE : HasMFDerivAt Iₓ Iₘ (e₀:X→M) (j₀ 0) eJet :=
      ((e₀.contMDiffOn_toFun.contMDiffAt (e₀.open_source.mem_nhds (hAxis 1))).mdifferentiableAt
        (by simp)).hasMFDerivAt
    exact (hE.comp (0:V) hJ).mfderiv
  have hF (y:Y)(j:J) :
      let d : V→L[ℝ]E := mfderiv I𝒱 Iₘ f 0
      Form.eval₂ η.form (f 0) (ψ.fundamental (ξ j) (f 0)) (d (y,0))=P y j := by
    dsimp only
    have he := congrArg (fun q:V→L[ℝ]E↦q (y,0)) hD
    change (mfderiv I𝒱 Iₘ f 0 : V→L[ℝ]E) (y,0)=eJet (0,(y,0)) at he
    change Form.eval₂ η.form (e₀ (1,0)) (ψ.fundamental (ξ j) (e₀ (1,0)))
      ((mfderiv I𝒱 Iₘ f 0 : V→L[ℝ]E) (y,0))=P y j
    exact (congrArg (Form.eval₂ η.form (e₀ (1,0)) (ψ.fundamental (ξ j) (e₀ (1,0)))) he).trans (hFree y j)
  have hP (i:K) :
      let d : V→L[ℝ]E := mfderiv I𝒱 Iₘ f 0
      0<Form.eval₂ η.form (f 0) (d (eₐ i 1)) (d (eₐ i Complex.I)) := by
    dsimp only
    change 0 < Form.eval₂ η.form (e₀ (1,0))
      ((mfderiv I𝒱 Iₘ f 0:V→L[ℝ]E) (eₐ i 1)) ((mfderiv I𝒱 Iₘ f 0:V→L[ℝ]E) (eₐ i Complex.I))
    exact (congrArg (fun d:V→L[ℝ]E↦0<Form.eval₂ η.form (e₀ (1,0)) (d (eₐ i 1)) (d (eₐ i Complex.I))) hD).mpr (hPos i)
  obtain ⟨q,hq,d,hDdom,hDU,hd0,hd0',_,hInv,hRead⟩ := exists_actualOriginalStockTransverseMomentCoordinates
    ψ η hη μ hμ B ξ f U hU h0 hf hSt hEq P hF hP
  let z := actualNativeTransverseCoordinateLift («L»:=L) («D»:=Dₗ) d.symm
  let e := z.trans e₀
  have hDN (y:V') (hy:y∈d.target) : d.symm y∈U := hDU (d.map_target hy)
  have hVal (x:X') : e x=e₀ (x.1,d.symm x.2) := rfl
  have hS (x:X') : x∈e.source↔x.2∈d.target := by
    change ((x.1∈(univ:Set L) ∧ x.2∈d.target) ∧ (x.1,d.symm x.2)∈e₀.source) ↔ _
    exact ⟨fun h↦h.1.2,fun h↦⟨⟨mem_univ _,h⟩,(walk x.1 (d.symm x.2) (hDN x.2 h)).1⟩⟩
  have hSource : e.source=(univ:Set L)×ˢd.target := by
    ext x
    exact (hS x).trans (by simp)
  have hd0s : (0:V)∈d.source := by rw [hDdom]; exact Metric.mem_ball_self hq
  have h0D : (0:V')∈d.target := hd0 ▸ d.map_source hd0s
  refine ⟨d.target,d.open_target,h0D,e,hSource,fun _ hx↦hx.1,?_,?_,?_⟩
  · intro l
    change e₀ (l,d.symm 0)=e₀ (l,0)
    rw [hd0']
  · intro l h x hx
    have hy := (hS x).1 hx
    have hh := hInv h x.2 hy
    refine ⟨(hS (l*x.1,R' h x.2)).2 hh.1,?_⟩
    change e₀ (l*x.1,d.symm (R' h x.2))=ψ.action (r l*integerTorusHom B h) (e₀ (x.1,d.symm x.2))
    have eq := (hAct l h (x.1,d.symm x.2) (walk x.1 _ (hDN _ hy)).1).2
    exact (congrArg (fun y:V↦e₀ (l*x.1,y)) hh.2).trans eq
  · intro x hx
    have hxt := (hS x).1 hx
    have hv := hRead x.2 hxt
    have hJ (v:D) : μ (e x) v=μ (f (d.symm x.2)) v := by
      rw [hVal,(walk x.1 (d.symm x.2) (hDN _ hxt)).2]
      exact (hμ.equivariant (r x.1) (f (d.symm x.2)) v).trans
        (congrArg (μ (f (d.symm x.2))) (actualAbelianAdjointAtOne_apply (r x.1)⁻¹ v))
    exact ⟨fun j↦(hJ (ξ j)).trans (hv.1 j),fun i↦(hJ _).trans (hv.2 i)⟩

#print axioms exists_actualOriginalWholeStockSignedChart
end CannasHarness.Chapter28ActualOriginalWholeStockSignedChart
