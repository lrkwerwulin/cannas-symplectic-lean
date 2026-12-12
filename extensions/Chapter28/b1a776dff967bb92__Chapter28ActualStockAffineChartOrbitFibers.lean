import CannasHarness.Chapter28ActualBookComparisonFromOriginalAffineCharts

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 4200000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open scoped Manifold ContDiff
namespace CannasHarness.Chapter28ActualStockAffineChartOrbitFibers
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Smooth.Ch27IntegerSubtorus
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualStockPeriodExponentialJet
open CannasHarness.Chapter28ActualBookMarkedMomentCoframe
open CannasHarness.Chapter28ActualBookComparisonFromOriginalAffineCharts
open CannasHarness.Chapter28ActualNativeOriginalAffineSignedChart

variable {J N I K E M S Y:Type} [Fintype J] [Fintype N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
local notation "G" => (N→Circle)
local notation "Dɢ" => CircleProductModel N
local notation "L" => (J→Circle)
local notation "Bᵣ" => (J→ℝ)
local notation "X" => (L×(Y×S))
local instance nativeAmbientAtlas : ChartedSpace Dɢ G := standardCircleProductChartedSpace N
local instance nativeAngularAtlas : ChartedSpace (CircleProductModel J) L := standardCircleProductChartedSpace J
local instance nativeMixedAtlas : ChartedSpace (CircleProductModel J×(Y×S)) X :=
  prodChartedSpace (CircleProductModel J) L (Y×S) (Y×S)

/-- Elementary phase calibration for the literal complex squared norm.
Kept local here so no associated-bundle subtree is replayed. -/
private theorem circlePhase_of_normSq (z w:ℂ) (h:Complex.normSq z=Complex.normSq w) :
    ∃a:Circle,(a:ℂ)*z=w := by
  have hs : ‖z‖^2=‖w‖^2 := by simpa only [Complex.normSq_eq_norm_sq] using h
  have hn : ‖z‖=‖w‖ := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with hh|hh
    · exact hh
    · linarith only [hh,norm_nonneg z,norm_nonneg w]
  by_cases hz:z=0
  · have hw : w=0 := norm_eq_zero.mp (hn.symm.trans (by simp [hz]))
    exact ⟨1,by simp [hz,hw]⟩
  · let a : Circle := ⟨w/z,mem_sphere_zero_iff_norm.mpr (by
      rw [norm_div,←hn,div_self (norm_ne_zero_iff.mpr hz)])⟩
    exact ⟨a,div_mul_cancel₀ w hz⟩

/-- The literal native affine chart used by marked Moser already
determines its actual orbit fibers, including collapsed weights and
a nonlinear free moment tail. The latter is not removed by assuming
it is zero or even: equality of that tail is a consequence of the
original native action and the original moment-map equivariance. -/
theorem actualStockAffineChart_equalMoment_coordinates
    (ψ:SmoothAction Dɢ G E M) (η:SymplecticForm E M) (μ:M→Dɢ→L[ℝ]ℝ)
    (hμ:IsMomentMap ψ η μ)
    (H:Subgroup G) (χ:H≃*(K→Circle)) (ρ:H→*(S≃L[ℝ]S)) (Ψ:S≃L[ℝ](K→ℂ))
    (κ:I≃K) (B:Basis (I⊕J) ℤ (N→ℤ)) (R:Basis (I⊕J) ℝ (N→ℝ))
    (γ:ℝ) (hγ:γ≠0)
    (hPhase:∀(h:H)(w:S)(k:K),Ψ (ρ h w) k=(χ h k:ℂ)*Ψ w k)
    (C:ActualStockMixedAffineChart Y B R H ρ Ψ κ γ ψ μ)
    (x y:X) (hx:x∈C.nativeChart.source) (hy:y∈C.nativeChart.source)
    (hXY:μ (C.nativeChart x)=μ (C.nativeChart y)) :
    ∃(l:L)(h:H),
      (l*x.1,x.2.1,ρ h x.2.2)=y ∧
      C.nativeChart y=ψ.action (actualBookStockFreeMonomial B l*h.val) (C.nativeChart x) := by
  have hA : C.lin x.2.1+C.tail x.2.2=C.lin y.2.1+C.tail y.2.2 := by
    have h := (C.affine x hx).symm.trans (hXY.trans (C.affine y hy))
    rw [add_assoc,add_assoc,add_left_cancel_iff] at h
    exact h
  have hRad (i:I) :
      Complex.normSq (Ψ x.2.2 (κ i))=Complex.normSq (Ψ y.2.2 (κ i)) := by
    have hh := congrArg (fun m:Dɢ→L[ℝ]ℝ↦m (actualStockPeriodExponentialJet (R (Sum.inl i)))) hA
    change (C.lin x.2.1+C.tail x.2.2) (actualStockPeriodExponentialJet (R (Sum.inl i))) =
      (C.lin y.2.1+C.tail y.2.2) (actualStockPeriodExponentialJet (R (Sum.inl i))) at hh
    simp only [add_apply,C.linear_active,C.tail_active,zero_add,neg_inj] at hh
    exact mul_left_cancel₀ hγ hh
  have hRad' (k:K) : Complex.normSq (Ψ x.2.2 k)=Complex.normSq (Ψ y.2.2 k) := by
    have hh := hRad (κ.symm k)
    rwa [κ.apply_symm_apply] at hh
  choose a ha using fun k:K↦circlePhase_of_normSq (Ψ x.2.2 k) (Ψ y.2.2 k) (hRad' k)
  let h : H := χ.symm a
  have hSlice : ρ h x.2.2=y.2.2 := by
    apply Ψ.injective
    funext k
    rw [hPhase]
    change (χ (χ.symm a) k:ℂ)*Ψ x.2.2 k=Ψ y.2.2 k
    rw [χ.apply_symm_apply]
    exact ha k
  let xh : X := (1*x.1,x.2.1,ρ h x.2.2)
  have hxh : xh∈C.nativeChart.source := C.stable 1 h x hx
  have hAct := C.equivariant 1 h x hx
  have hInv := actualOriginalMoment_invariant_of_abelian ψ η μ hμ
    (actualBookStockFreeMonomial B (1:L)*h.val) (C.nativeChart x)
  have hSame : μ (C.nativeChart xh)=μ (C.nativeChart x) := (congrArg μ hAct).trans hInv
  rw [C.affine xh hxh,C.affine x hx] at hSame
  change μ (C.nativeChart (1,0,0))+C.lin x.2.1+C.tail (ρ h x.2.2)=
    μ (C.nativeChart (1,0,0))+C.lin x.2.1+C.tail x.2.2 at hSame
  have hTail : C.tail y.2.2=C.tail x.2.2 := by
    have hD := add_left_cancel hSame
    rwa [hSlice] at hD
  have hL : C.lin x.2.1=C.lin y.2.1 := by
    rw [hTail] at hA
    exact add_right_cancel hA
  have hY : x.2.1=y.2.1 := by
    apply C.coframe.injective
    funext j
    have hh := congrArg (fun m:Dɢ→L[ℝ]ℝ↦m (actualStockPeriodExponentialJet (R (Sum.inr j)))) hL
    simpa only [C.linear_free] using hh
  let l : L := y.1*x.1⁻¹
  have hEq : (l*x.1,x.2.1,ρ h x.2.2)=y :=
    Prod.ext (by change (y.1*x.1⁻¹)*x.1=y.1; simp [mul_assoc]) (Prod.ext hY hSlice)
  refine ⟨l,h,hEq,?_⟩
  have hψ := C.equivariant l h x hx
  rwa [hEq] at hψ

/-- Literal native moment fibers within the original actual chart
target are orbits for the original full stock group. No orbit
space, reduced form, or global fiber-connectedness is supplied. -/
theorem actualStockAffineChart_fiber_iff_fullOrbit
    (ψ:SmoothAction Dɢ G E M) (η:SymplecticForm E M) (μ:M→Dɢ→L[ℝ]ℝ)
    (hμ:IsMomentMap ψ η μ)
    (H:Subgroup G) (χ:H≃*(K→Circle)) (ρ:H→*(S≃L[ℝ]S)) (Ψ:S≃L[ℝ](K→ℂ))
    (κ:I≃K) (B:Basis (I⊕J) ℤ (N→ℤ)) (R:Basis (I⊕J) ℝ (N→ℝ))
    (γ:ℝ) (hγ:γ≠0)
    (hPhase:∀(h:H)(w:S)(k:K),Ψ (ρ h w) k=(χ h k:ℂ)*Ψ w k)
    (C:ActualStockMixedAffineChart Y B R H ρ Ψ κ γ ψ μ)
    (p q:M) (hp:p∈C.nativeChart.target) (hq:q∈C.nativeChart.target) :
    μ p=μ q ↔ ∃g:G,ψ.action g p=q := by
  constructor
  · intro he
    let x := C.nativeChart.symm p
    let y := C.nativeChart.symm q
    have hx : C.nativeChart x=p := C.nativeChart.right_inv hp
    have hy : C.nativeChart y=q := C.nativeChart.right_inv hq
    have hXY : μ (C.nativeChart x)=μ (C.nativeChart y) := by rw [hx,hy,he]
    obtain ⟨l,h,_,hEq⟩ := actualStockAffineChart_equalMoment_coordinates ψ η μ hμ H χ ρ Ψ κ B R γ hγ hPhase
      C x y (C.nativeChart.symm.map_source hp) (C.nativeChart.symm.map_source hq) hXY
    refine ⟨actualBookStockFreeMonomial B l*h.val,?_⟩
    rw [hx,hy] at hEq
    exact hEq.symm
  · rintro ⟨g,rfl⟩
    exact (actualOriginalMoment_invariant_of_abelian ψ η μ hμ g p).symm

#print axioms actualStockAffineChart_equalMoment_coordinates
#print axioms actualStockAffineChart_fiber_iff_fullOrbit
end CannasHarness.Chapter28ActualStockAffineChartOrbitFibers
