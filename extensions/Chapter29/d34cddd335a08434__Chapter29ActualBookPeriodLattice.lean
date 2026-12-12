import CannasHarness.Chapter29BookUnitPeriod
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
noncomputable section
open Set Module
namespace CannasHarness.Chapter29ActualBookPeriodLattice

/-- Exact original subgroup membership,not just a coordinate slogan:
integer coefficients in a REAL frame matching the ACTUAL Z-basis are
equivalent to membership in that unchanged subgroup. -/
theorem actual_lattice_mem_iff_real_coordinates_integer
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}
    (Gamma : AddSubgroup V) (BZ : Basis (Fin n) ℤ Gamma) (R : Basis (Fin n) ℝ V)
    (hR : ∀i,R i=(BZ i).val) (v : V) :
    v∈Gamma↔∀i : Fin n,∃k : ℤ,R.repr v i=(k : ℝ) := by
  constructor
  · intro hv i
    let z : Gamma := ⟨v,hv⟩
    refine ⟨BZ.repr z i,?_⟩
    have hExp : v=∑j : Fin n,(BZ.repr z j : ℝ)•R j := by
      have h := congrArg (fun a : Gamma↦Gamma.subtype a) (BZ.sum_repr z)
      simpa only [map_sum,map_zsmul,AddSubgroup.subtype_apply,
        ←Int.cast_smul_eq_zsmul ℝ,hR] using h.symm
    have h := congrArg (fun a : V↦R.repr a i) hExp
    simpa [map_sum,Basis.repr_self,Finsupp.single_apply] using h
  · intro h
    choose k hk using h
    let z : Gamma := ∑j : Fin n,k j•BZ j
    have hVal : z.val=v := by
      calc
        z.val=∑j : Fin n,(k j : ℝ)•R j := by
          change Gamma.subtype (∑j : Fin n,k j•BZ j)=_
          simp only [map_sum,map_zsmul,AddSubgroup.subtype_apply,←Int.cast_smul_eq_zsmul ℝ,hR]
        _=∑j : Fin n,R.repr v j•R j := by simp_rw [←hk]
        _=v := R.sum_repr v
    exact hVal ▸ z.property

open CannasHarness.Chapter28MinimalHalfspaceSelection
open CannasHarness.Chapter28SelectedIntegralSurjectivity
open CannasHarness.Chapter28AnyActiveBasisExtension
open CannasHarness.Chapter29OriginalKernelPivotData
open CannasHarness.Chapter29ActiveRealNormalKernel
open CannasHarness.Chapter29OriginalResidualMoment
open CannasHarness.Chapter29BookUnitPeriod
variable {D I : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  (Gamma : AddSubgroup D) (normal : I→Gamma) (bounds : I→ℝ) {m n : ℕ}
  (Z0 : Basis (Fin m) ℤ Gamma) (R0 : Basis (Fin m) ℝ D) (h0 : ∀i,(Z0 i).val=R0 i)
  (P : Set (D→L[ℝ]ℝ))
  (S : ActualIrredundantHalfspaceSelection (actualOriginalNormalEvaluation Gamma normal) bounds P)
  (hCompact : IsCompact P) (q : D→L[ℝ]ℝ) (hq : q∈P)
  (hPrim : ∀i∈S.indices,∀k : ℤ,∀v : Gamma,normal i=k•v→IsUnit k)
  (hCharts : ∀p∈P.extremePoints ℝ,Nonempty (ActualOriginalIntegralOrthantGerm (J:=Fin n) Gamma P p))

/-- Exact native unit-time period kernel is the ORIGINAL Gamma,
not an unspecified real frame lattice. The matching frame is the
already CONSTRUCTED real extension of the actual full pivot Z-basis. -/
theorem actualBookResidualParameterExp_one_iff_original_lattice (v : D) :
    actualBookResidualParameterExp Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts v 1=1↔v∈Gamma := by
  rw [actualBookResidualParameterExp_one_iff]
  let B := (actualOriginalNormalPivotData Gamma normal bounds P S hCompact q hq hPrim hCharts).basis
  let R := actualResidualRealBasis Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
  have hR (i : Fin n) : R i=(B i).val :=
    actualPeriodBasisRealExtension_value Gamma Z0 R0 h0 B i
  simpa only [Basis.coord_apply] using
    (actual_lattice_mem_iff_real_coordinates_integer Gamma B R hR v).symm
open scoped Manifold
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter29ResidualNativeLieEquiv

/-- The TRUE unit-period native generator is itself a genuine
continuous-linear isomorphism from the ORIGINAL Lie algebra D. -/
def actualBookResidualLieEquiv :
    letI := standardCircleProductChartedSpace (Fin n)
    D≃L[ℝ]TangentSpace 𝓘(ℝ,CircleProductModel (Fin n)) (1 : Fin n→Circle) := by
  letI := standardCircleProductChartedSpace (Fin n)
  change D≃L[ℝ]CircleProductModel (Fin n)
  exact (actualResidualLieEquiv Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts).trans
    ((LinearEquiv.smulOfNeZero ℝ (CircleProductModel (Fin n)) (2*Real.pi) (by positivity)).toContinuousLinearEquiv)

theorem actualBookResidualLieEquiv_generator (v : D) :
    letI := standardCircleProductChartedSpace (Fin n)
    actualBookResidualNativeGenerator Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts v=
      actualBookResidualLieEquiv Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts v := by
  letI := standardCircleProductChartedSpace (Fin n)
  rw [actualBookResidualNativeGenerator_scale,actualResidualLieEquiv_generator]
  rfl

theorem actualBookResidualNativeGenerator_bijective :
    letI := standardCircleProductChartedSpace (Fin n)
    Function.Bijective (actualBookResidualNativeGenerator Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts) := by
  letI := standardCircleProductChartedSpace (Fin n)
  have heq : actualBookResidualNativeGenerator Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts=
      actualBookResidualLieEquiv Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts :=
    funext (actualBookResidualLieEquiv_generator Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts)
  rw [heq]
  exact (actualBookResidualLieEquiv Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts).bijective

/-- Every point of the ACTUAL residual standard torus is reached by
the original unit-time exponential,not just a dense subgroup. -/
theorem actualBookResidualParameterExp_time_one_surjective :
    Function.Surjective (fun v : D↦actualBookResidualParameterExp Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts v 1) := by
  intro g
  choose a ha using fun i : Fin n↦Circle.exp_surjective (g i)
  let B := actualResidualRealBasis Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
  let v := B.equivFun.symm (fun i : Fin n↦a i/(2*Real.pi))
  refine ⟨v,?_⟩
  funext i
  change actualBookResidualParameterExp Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts v 1 i=g i
  rw [actualBookResidualParameterExp_value]
  have hc : 2*Real.pi≠0 := by positivity
  have hCoord : B.coord i v=a i/(2*Real.pi) := by
    change B.equivFun (B.equivFun.symm (fun i : Fin n↦a i/(2*Real.pi))) i=_
    rw [B.equivFun.apply_symm_apply]
  change Circle.exp (2*Real.pi*1*(B.coord i v))=g i
  rw [hCoord]
  have hArg : 2*Real.pi*1*(a i/(2*Real.pi))=a i := by field_simp [hc]
  rw [hArg]
  exact ha i
end CannasHarness.Chapter29ActualBookPeriodLattice

