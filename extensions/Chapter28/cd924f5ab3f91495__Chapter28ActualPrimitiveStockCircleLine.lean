import CannasHarness.Chapter28ActualStockPeriodOneCircleRestriction

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section
open Set Function Module Topology
open scoped ContDiff Manifold BigOperators
namespace CannasHarness.Chapter28ActualPrimitiveStockCircleLine
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Chapter28ActualStockPeriodOneCircleRestriction
open CannasHarness.Chapter29StandardCircleProductManifold

variable {K : Type} [Fintype K]
local instance nativeStockAtlas : ChartedSpace (CircleProductModel K) (K→Circle) :=
  standardCircleProductChartedSpace K
local instance nativeClockAtlas : ChartedSpace (CircleProductModel (Fin 1)) (Fin 1→Circle) :=
  standardCircleProductChartedSpace (Fin 1)

/-- This specific, fixed normalized one-dimensional clock really
covers the whole standard one-factor product torus. -/
theorem actualStockScalarPeriodLine_surjective :
    Surjective (fun t:ℝ↦actualTorusPeriodization (t•(1:Fin 1→ℝ))) := by
  intro a
  obtain ⟨t,ht⟩ := periodOneCircle_surjective_open.1 (a 0)
  refine ⟨t,?_⟩
  funext i
  fin_cases i
  change periodOneCircle (t*1)=a 0
  simpa only [mul_one] using ht

/-- Entire image of the actual integral circle, not just its
infinitesimal direction or identity component. -/
theorem actualStockIntegerCircle_range_eq_periodized_line (z:K→ℤ) :
    range (actualStockIntegerCircle z)=
      range (fun t:ℝ↦actualTorusPeriodization (t•realIntegerLatticePoint z)) := by
  let γ : ℝ→(Fin 1→Circle) := fun t↦actualTorusPeriodization (t•(1:Fin 1→ℝ))
  have h (t:ℝ) : actualStockIntegerCircle z (γ t)=
      actualTorusPeriodization (t•realIntegerLatticePoint z) :=
    funext (fun i↦actualStockIntegerCircle_period z t i)
  ext y
  constructor
  · rintro ⟨a,rfl⟩
    obtain ⟨t,rfl⟩ := actualStockScalarPeriodLine_surjective a
    exact ⟨t,(h t).symm⟩
  · rintro ⟨t,rfl⟩
    exact ⟨γ t,h t⟩

omit [Fintype K] in
private theorem pow_product_finite (g:Circle) (s:Finset K) (f:K→ℤ) :
    (∏ i∈s,g^(f i))=g^(∑ i∈s,f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj,Finset.sum_insert hj,ih,zpow_add]

/-- The actual primitive map is faithful from a literal integral
left readout; no absolute-value or real inverse is substituted. -/
theorem actualStockIntegerCircle_injective_of_int_readout (z c:K→ℤ)
    (h : ∑ i,z i*c i=1) : Injective (actualStockIntegerCircle z) := by
  intro a b hab
  have hp (i:K) : a 0^(z i)=b 0^(z i) := by
    have he := congrFun hab i
    change (∏ j:Fin 1,a j^(z i))=(∏j:Fin 1,b j^(z i)) at he
    simpa only [Fin.prod_univ_one] using he
  have hv (g:Circle) : (∏i,(g^(z i))^(c i))=g := by
    simp_rw [←zpow_mul]
    rw [pow_product_finite,h,zpow_one]
  have he : (∏i,(a 0^(z i))^(c i))=(∏i,(b 0^(z i))^(c i)) :=
    Finset.prod_congr rfl (fun i _↦congrArg (fun t:Circle↦t^(c i)) (hp i))
  have he' : a 0=b 0 := (hv (a 0)).symm.trans (he.trans (hv (b 0)))
  funext i
  fin_cases i
  exact he'

/-- Every genuine ambient integer basis column has its literal
integer left coordinate readout, irrespective of signs. -/
theorem actualBasisColumn_has_int_readout {I:Type} (B:Basis I ℤ (K→ℤ)) (j:I) :
    ∃ c:K→ℤ,∑i,B j i*c i=1 := by
  classical
  let Q := Pi.basisFun ℤ K
  let c (i:K) := B.coord j (Q i)
  refine ⟨c,?_⟩
  have h := congrArg (B.coord j) (Q.sum_repr (B j))
  change B.coord j (∑i,Q.repr (B j) i • Q i)=B.coord j (B j) at h
  have hf (i:K) : Q.repr (B j) i=B j i := by
    exact Pi.basisFun_repr ℤ K (B j) i
  have hh : (∑i,B j i*c i)=B.coord j (B j) := calc
    _ = ∑i,B.coord j (Q.repr (B j) i • Q i) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [map_smul,hf]
      rfl
    _ = _ := by simpa only [map_sum] using h
  rw [hh]
  simp [Basis.coord_apply,Basis.repr_self]

/-- An actual ambient basis primitive is a compact embedded
circle in the literal original torus, not just an injective Lie jet. -/
theorem actualStockBasisCircle_isClosedEmbedding {I:Type} (B:Basis I ℤ (K→ℤ)) (j:I) :
    IsClosedEmbedding (actualStockIntegerCircle (B j) : (Fin 1→Circle)→(K→Circle)) := by
  obtain ⟨c,hc⟩ := actualBasisColumn_has_int_readout B j
  exact (actualStockIntegerCircle_smooth (B j)).continuous.isClosedEmbedding
    (actualStockIntegerCircle_injective_of_int_readout (B j) c hc)

/-- For a true integer Bézout readout, the actual returns are exactly integers. -/
theorem actualStockIntegerCircle_returns_exact_integers_of_int_readout (z c:K→ℤ)
    (hRead:∑i,z i*c i=1) (t:ℝ) :
    actualTorusPeriodization (t•realIntegerLatticePoint z)=1 ↔
      ∃m:ℤ,t=(m:ℝ) := by
  let γ : ℝ→(Fin 1→Circle) := fun s↦actualTorusPeriodization (s•(1:Fin 1→ℝ))
  let σ := actualStockIntegerCircle z
  have he : σ (γ t)=actualTorusPeriodization (t•realIntegerLatticePoint z) :=
    funext (fun i↦actualStockIntegerCircle_period z t i)
  rw [←he,←map_one σ,(actualStockIntegerCircle_injective_of_int_readout z c hRead).eq_iff]
  constructor
  · intro h
    have h₀ := congrFun h (0:Fin 1)
    change Circle.exp (2*Real.pi*(t*1))=1 at h₀
    rw [mul_one,Circle.exp_eq_one] at h₀
    obtain ⟨m,hm⟩ := h₀
    have hp : (2*Real.pi:ℝ)≠0 := by positivity
    exact ⟨m,mul_left_cancel₀ hp (by simpa only [mul_comm ((m:ℤ):ℝ)] using hm)⟩
  · rintro ⟨m,rfl⟩
    funext i
    change Circle.exp (2*Real.pi*((m:ℝ)*1))=1
    rw [mul_one,Circle.exp_two_pi_mul_int]

/-- The complete actual period lattice of each genuine ambient
primitive basis circle is exactly integer clock returns. -/
theorem actualStockBasisCircle_returns_exact_integers {I:Type}
    (B:Basis I ℤ (K→ℤ)) (j:I) (t:ℝ) :
    actualTorusPeriodization (t•realIntegerLatticePoint (B j))=1 ↔
      ∃m:ℤ,t=(m:ℝ) := by
  obtain ⟨c,hc⟩ := actualBasisColumn_has_int_readout B j
  exact actualStockIntegerCircle_returns_exact_integers_of_int_readout (B j) c hc t

end CannasHarness.Chapter28ActualPrimitiveStockCircleLine
