import CannasHarness.CodexAIGCChapter24NativeTangentSliceComplement
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.Algebra.Monoid

set_option autoImplicit false
noncomputable section
open scoped Manifold ContDiff BigOperators Topology
open Set Filter Topology

namespace CannasHarness.Smooth.Ch24FiniteSlice

variable {D G E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

local notation "Iₑ" => 𝓘(ℝ,E)

def centeredNativeChart (p : M) (x : M) : E :=
  chartAt E p x - chartAt E p p

theorem centeredNativeChart_smooth (p : M) :
    ContMDiffOn Iₑ Iₑ ∞ (centeredNativeChart (E := E) p) (chartAt E p).source := by
  have h : ContMDiffOn Iₑ Iₑ ∞ (chartAt E p : M → E) (chartAt E p).source :=
    contMDiffOn_chart (I := Iₑ)
  exact h.sub contMDiffOn_const

theorem centeredNativeChart_derivative (p : M) :
    HasMFDerivAt Iₑ Iₑ (centeredNativeChart (E := E) p) p (ContinuousLinearMap.id ℝ E) := by
  have h := (contMDiffAt_extChartAt (I := Iₑ) (n := ∞) (x := p)).mdifferentiableAt (by simp)
  have hD := h.hasMFDerivAt
  rw [mfderiv_extChartAt_self] at hD
  have hc : HasMFDerivAt Iₑ Iₑ (chartAt E p : M → E) p (ContinuousLinearMap.id ℝ E) := hD
  have hZ : HasMFDerivAt Iₑ Iₑ (fun _ : M ↦ chartAt E p p) p (0 : E →L[ℝ] E) :=
    hasMFDerivAt_const _ _
  have hb := hc.sub hZ
  change HasMFDerivAt Iₑ Iₑ (centeredNativeChart (E := E) p) p
    (ContinuousLinearMap.id ℝ E - (0 : E →L[ℝ] E)) at hb
  exact (congrArg (fun L : E →L[ℝ] E ↦
    HasMFDerivAt Iₑ Iₑ (centeredNativeChart (E := E) p) p L) (sub_zero _)).mp hb

variable (ψ : SmoothAction D G E M) (p : M) [Fintype ↥(ψ.stabilizer p)]

/-- The actual averaged manifold coordinate for the finite stabilizer,
using the derivatives of its true fixed-element diffeomorphisms. -/
def nativeStabilizerAverage (x : M) : E :=
  (Fintype.card ↥(ψ.stabilizer p) : ℝ)⁻¹ •
    ∑ g : ψ.stabilizer p, stabilizerTangent ψ p g⁻¹ (centeredNativeChart (E := E) p (ψ.action g.val x))

def nativeStabilizerChartDomain : Set M :=
  {x | ∀ g : ψ.stabilizer p, ψ.action g.val x ∈ (chartAt E p).source}

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem nativeStabilizerChartDomain_open :
    IsOpen (nativeStabilizerChartDomain ψ p) := by
  have he : nativeStabilizerChartDomain ψ p =
      ⋂ g : ψ.stabilizer p, (ψ.action g.val) ⁻¹' (chartAt E p).source := by
    ext x
    simp [nativeStabilizerChartDomain]
  rw [he]
  exact isOpen_iInter_of_finite fun g ↦ (chartAt E p).open_source.preimage
    (fixedElement_contMDiff ψ g.val).continuous

omit [IsManifold 𝓘(ℝ,E) ∞ M] [Fintype ↥(ψ.stabilizer p)] in
theorem nativeStabilizerChartDomain_contains :
    p ∈ nativeStabilizerChartDomain ψ p := by
  intro g
  rw [show ψ.action g.val p = p from g.property]
  exact mem_chart_source E p

theorem nativeStabilizerAverage_smooth :
    ContMDiffOn Iₑ Iₑ ∞ (nativeStabilizerAverage ψ p) (nativeStabilizerChartDomain ψ p) := by
  let U := nativeStabilizerChartDomain ψ p
  have hterm (g : ψ.stabilizer p) : ContMDiffOn Iₑ Iₑ ∞
      (fun x ↦ stabilizerTangent ψ p g⁻¹ (centeredNativeChart (E := E) p (ψ.action g.val x))) U := by
    have hb := (centeredNativeChart_smooth p).comp
      ((fixedElement_contMDiff ψ g.val).contMDiffOn (s := U)) (fun _ hx ↦ hx g)
    exact (stabilizerTangent ψ p g⁻¹).contMDiff.comp_contMDiffOn hb
  have hsum : ContMDiffOn Iₑ Iₑ ∞
      (fun x ↦ ∑ g : ψ.stabilizer p,
        stabilizerTangent ψ p g⁻¹ (centeredNativeChart (E := E) p (ψ.action g.val x))) U :=
    contMDiffOn_finsetSum (fun g _ ↦ hterm g)
  let L : E →L[ℝ] E := (Fintype.card ↥(ψ.stabilizer p) : ℝ)⁻¹ • ContinuousLinearMap.id ℝ E
  exact L.contMDiff.comp_contMDiffOn hsum

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem nativeStabilizerAverage_base : nativeStabilizerAverage ψ p p = 0 := by
  have hFix (g : ψ.stabilizer p) : ψ.action g.val p = p := g.property
  simp [nativeStabilizerAverage,centeredNativeChart,hFix]

theorem nativeStabilizerAverage_derivative :
    HasMFDerivAt Iₑ Iₑ (nativeStabilizerAverage ψ p) p (ContinuousLinearMap.id ℝ E) := by
  let T := stabilizerTangent ψ p
  let u := fun (g : ψ.stabilizer p) (x : M) ↦ T g⁻¹ (centeredNativeChart (E := E) p (ψ.action g.val x))
  let J := ContinuousLinearMap.id ℝ E
  have hterm (g : ψ.stabilizer p) : HasMFDerivAt Iₑ Iₑ (u g) p J := by
    have hFix : ψ.action g.val p = p := g.property
    have hf : HasMFDerivAt Iₑ Iₑ (ψ.action g.val) p (T g) :=
      ((fixedElement_contMDiff ψ g.val).mdifferentiableAt (by simp)).hasMFDerivAt
    have hc : HasMFDerivAt Iₑ Iₑ (centeredNativeChart (E := E) p) (ψ.action g.val p) J := by
      rw [hFix]
      exact centeredNativeChart_derivative p
    have hC := hc.comp p hf
    have hL := (T g⁻¹).hasFDerivAt.hasMFDerivAt (𝕜 := ℝ)
      (x := (centeredNativeChart (E := E) p ∘ ψ.action g.val) p)
    have hD := hL.comp p hC
    have hEq : (T g⁻¹).comp (J.comp (T g)) = J := by
      apply ContinuousLinearMap.ext
      intro x
      change T g⁻¹ (T g x) = x
      rw [← stabilizerTangent_mul,inv_mul_cancel,stabilizerTangent_one]
    exact (congrArg (fun L : E →L[ℝ] E ↦ HasMFDerivAt Iₑ Iₑ (u g) p L) hEq).mp hD
  have hR (s : Finset ↥(ψ.stabilizer p)) : HasMFDerivAt Iₑ Iₑ (∑ g ∈ s, u g) p (∑ _ ∈ s, J) := by
    classical
    induction s using Finset.induction_on with
    | empty =>
        rw [Finset.sum_empty,Finset.sum_empty]
        exact hasMFDerivAt_const (I := Iₑ) (I' := Iₑ) (0 : E) p
    | insert a s ha ih =>
        rw [Finset.sum_insert ha,Finset.sum_insert ha]
        exact (hterm a).add ih
  have hS := hR (Finset.univ : Finset ↥(ψ.stabilizer p))
  have hD := hS.const_smul ((Fintype.card ↥(ψ.stabilizer p) : ℝ)⁻¹)
  have hId : ((Fintype.card ↥(ψ.stabilizer p) : ℝ)⁻¹ •
      ∑ _ : ψ.stabilizer p, J) = J := by
    rw [Finset.sum_const,Finset.card_univ,← Nat.cast_smul_eq_nsmul ℝ,smul_smul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero),one_smul]
  have hh := (congrArg (fun L : E →L[ℝ] E ↦
      HasMFDerivAt Iₑ Iₑ (((Fintype.card ↥(ψ.stabilizer p) : ℝ)⁻¹) • ∑ g, u g) p L) hId).mp hD
  have hfun : (((Fintype.card ↥(ψ.stabilizer p) : ℝ)⁻¹) • ∑ g, u g) =
      nativeStabilizerAverage ψ p := by
    funext x
    simp only [nativeStabilizerAverage,Pi.smul_apply,Finset.sum_apply,u,T]
  rw [hfun] at hh
  exact hh

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- Exact equivariance, by reindexing the finite sum by right translation.
No source restrictions are needed for this equality of total formulas. -/
theorem nativeStabilizerAverage_equivariant (h : ψ.stabilizer p) (x : M) :
    nativeStabilizerAverage ψ p (ψ.action h.val x) =
      stabilizerTangent ψ p h (nativeStabilizerAverage ψ p x) := by
  unfold nativeStabilizerAverage
  rw [map_smul,map_sum]
  congr 1
  have hlocal (g : ψ.stabilizer p) :
      stabilizerTangent ψ p g⁻¹ (centeredNativeChart (E := E) p (ψ.action g.val (ψ.action h.val x))) =
        stabilizerTangent ψ p h
          (stabilizerTangent ψ p (g*h)⁻¹ (centeredNativeChart (E := E) p (ψ.action (g*h).val x))) := by
    have hg : h*(g*h)⁻¹ = g⁻¹ := by group
    rw [← stabilizerTangent_mul,hg]
    exact congrArg (fun z ↦ stabilizerTangent ψ p g⁻¹ (centeredNativeChart (E := E) p z))
      (ψ.mul g.val h.val x).symm
  calc
    _ = ∑ g : ψ.stabilizer p,
        stabilizerTangent ψ p h
          (stabilizerTangent ψ p (g*h)⁻¹ (centeredNativeChart (E := E) p (ψ.action (g*h).val x))) :=
        Finset.sum_congr rfl (fun g _ ↦ hlocal g)
    _ = _ := Equiv.sum_comp (Equiv.mulRight h) (fun g : ψ.stabilizer p ↦
      stabilizerTangent ψ p h (stabilizerTangent ψ p g⁻¹
        (centeredNativeChart (E := E) p (ψ.action g.val x))))
end CannasHarness.Smooth.Ch24FiniteSlice
