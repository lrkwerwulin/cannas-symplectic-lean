import CannasHarness.Chapter16ActualProjectiveHypersurfaceRelativeZeroChart

/-! The actual relative chart on the original zero-locus subtype. Its
inverse targets the same ambient projective space, with a native jet. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter TopologicalSpace Topology
open scoped Manifold ContDiff Topology
open CannasHarness.Ch16RegularProjectiveHypersurface
  CannasHarness.Chapter24ActualOrdinaryProjectiveAtlas
  CannasHarness.Chapter24ActualOrdinaryProjectivePivots
local notation "Q" => ActualOrdinaryProjective
local notation "V" => OrdinaryProjectiveModel
local notation "C" => ordinaryStdChart
@[reducible] local instance instRawProjectiveHypersurfaceRelativeZeroChartAtlas (d : ℕ) :
    ChartedSpace (V d) (Q d) := actualOrdinaryProjectiveChartedSpace d

theorem raw_actual_homogeneous_zero_subtype_chart
    {n k : ℕ} (P : ActualHomogeneousPolynomial (n+2) k) (p : ↥(actualHomogeneousProjectiveZero P))
    (i : Fin (n+2)) (j : Fin (n+1)) (hp : p.val ∈ (C i).source)
    (h : fderiv ℂ (actualHomogeneousDehomogenize P i) (C i p.val) (Pi.single j (1 : ℂ)) ≠ 0) :
    let A := actualNativeRegularProjectiveZeroWindow P p.val i j hp h
    let e := actualRegularProjectiveZeroSubtypeChart P p i j hp h
    p ∈ e.source ∧
    e.source = {z : ↥(actualHomogeneousProjectiveZero P) |
       z.val ∈ A.chart.source ∧ A.chart z.val ∈ A.inverse_window} ∧
    e.target = A.slice ∧
    (∀ z : ↥(actualHomogeneousProjectiveZero P), e z = (A.chart z.val).1) ∧
    ContMDiffOn (𝓘(ℂ,V n)) 𝓘(ℂ,V (n+1)) ω
      ((Subtype.val : ↥(actualHomogeneousProjectiveZero P) → Q (n+1)) ∘ e.symm) e.target := by
  exact ⟨actualRegularProjectiveZeroSubtypeChart_mem_source P p i j hp h,rfl,rfl,
    fun _ => rfl,
    (actualNativeRegularProjectiveZeroWindow P p.val i j hp h).localZeroSubtypeChart_ambient_inverse_analytic
      p.property⟩

theorem raw_actual_homogeneous_zero_subtype_chart_ambient_jet
    {n k : ℕ} {P : ActualHomogeneousPolynomial (n+2) k} {p : Q (n+1)}
    (A : NativeRegularProjectiveZeroWindow P p) (hp : p ∈ actualHomogeneousProjectiveZero P)
    (x : A.localParamOpens) :
    let e := A.localZeroSubtypeChart hp
    (e.symm x.val).val = A.localParamOnOpens x ∧
    (mfderiv (𝓘(ℂ,V n)) 𝓘(ℂ,V (n+1))
      ((Subtype.val : ↥(actualHomogeneousProjectiveZero P) → Q (n+1)) ∘ e.symm) x.val :
        V n →L[ℂ] V (n+1)) = mfderiv (𝓘(ℂ,V n)) 𝓘(ℂ,V (n+1)) A.localParamOnOpens x := by
  exact ⟨congrArg Subtype.val (A.localZeroSubtypeChart_inverse_original_param hp x),
    A.localZeroSubtypeChart_ambient_inverse_mfderiv hp x⟩

#print axioms raw_actual_homogeneous_zero_subtype_chart
#print axioms raw_actual_homogeneous_zero_subtype_chart_ambient_jet
