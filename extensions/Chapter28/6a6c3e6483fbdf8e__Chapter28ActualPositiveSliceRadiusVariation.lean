import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set
open scoped ContDiff
namespace CannasHarness.Chapter28ActualPositiveSliceRadiusVariation

/-- Vary a nonzero complex coordinate along its true phase ray.
At a zero reference coordinate it is kept zero; no square-root
regularity at zero is asserted or used. -/
def actualPositiveSliceRadiusVariation (z:ℂ) (r:ℝ) : ℂ :=
  if z=0 then 0 else Real.sqrt (r/Complex.normSq z) • z

theorem actualPositiveSliceRadiusVariation_base (z:ℂ) :
    actualPositiveSliceRadiusVariation z (Complex.normSq z)=z := by
  by_cases hz:z=0
  · simp [actualPositiveSliceRadiusVariation,hz]
  · rw [actualPositiveSliceRadiusVariation,if_neg hz,
      div_self ((Complex.normSq_pos.mpr hz).ne'),Real.sqrt_one,one_smul]

theorem actualPositiveSliceRadiusVariation_normSq (z:ℂ) (hz:z≠0) (r:ℝ) (hr:0≤r) :
    Complex.normSq (actualPositiveSliceRadiusVariation z r)=r := by
  have h := Complex.normSq_pos.mpr hz
  rw [actualPositiveSliceRadiusVariation,if_neg hz,Complex.real_smul,Complex.normSq_mul,
    Complex.normSq_ofReal,Real.mul_self_sqrt (div_nonneg hr h.le),div_mul_cancel₀ _ h.ne']

variable {P K:Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [Fintype K]

/-- In exactly the coordinates nonzero at the given actual slice
point, choose a genuinely smooth change of squared radius. The zero
pattern is preserved on a true ambient open neighborhood. -/
theorem exists_actualPositiveSliceRadiusVariation
    (z:K→ℂ) (r:P→K→ℝ) (hr:∀k:K,ContDiff ℝ ∞ (fun q:P↦r q k))
    (c:P) (hc:∀k:K,r c k=Complex.normSq (z k)) :
    ∃ U:Set P, IsOpen U ∧ c∈U ∧
      let w (q:P) (k:K) := actualPositiveSliceRadiusVariation (z k) (r q k)
      ContDiffOn ℝ ∞ w U ∧ w c=z ∧
      ∀q∈U,∀k:K,(w q k=0 ↔ z k=0) ∧ (z k≠0→Complex.normSq (w q k)=r q k) := by
  let U₀ (k:K) : Set P := if z k=0 then univ else {q|0<r q k}
  let U := ⋂k:K,U₀ k
  let w (q:P) (k:K) := actualPositiveSliceRadiusVariation (z k) (r q k)
  have hOp : IsOpen U := isOpen_iInter_of_finite (fun k↦by
    by_cases hk:z k=0
    · simpa only [U₀,if_pos hk] using (isOpen_univ : IsOpen (univ:Set P))
    · simpa only [U₀,if_neg hk] using isOpen_lt continuous_const (hr k).continuous)
  have hU (q:P) (hq:q∈U) (k:K) (hk:z k≠0) : 0<r q k := by
    have h := mem_iInter.mp hq k
    simpa only [U₀,if_neg hk,mem_setOf_eq] using h
  have hC : c∈U := by
    apply mem_iInter.mpr
    intro k
    by_cases hk:z k=0
    · simp [U₀,hk]
    · simpa only [U₀,if_neg hk,mem_setOf_eq,hc] using Complex.normSq_pos.mpr hk
  have hw : ContDiffOn ℝ ∞ w U := by
    apply contDiffOn_pi.mpr
    intro k
    by_cases hk:z k=0
    · simpa only [w,actualPositiveSliceRadiusVariation,if_pos hk] using
        (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ : P↦(0:ℂ)) U)
    · let b := Complex.normSq (z k)
      have hb : 0<b := Complex.normSq_pos.mpr hk
      have hD : ContDiff ℝ ∞ (fun q:P↦r q k/b) := (hr k).div_const b
      have hS := hD.contDiffOn.sqrt (fun q hq↦(div_pos (hU q hq k hk) hb).ne')
      simpa only [w,actualPositiveSliceRadiusVariation,if_neg hk,b] using hS.smul_const (z k)
  have hBase : w c=z := funext (fun k↦by
    change actualPositiveSliceRadiusVariation (z k) (r c k)=z k
    rw [hc,actualPositiveSliceRadiusVariation_base])
  refine ⟨U,hOp,hC,hw,hBase,?_⟩
  intro q hq k
  by_cases hk:z k=0
  · change (actualPositiveSliceRadiusVariation (z k) (r q k)=0 ↔ z k=0) ∧
      (z k≠0→Complex.normSq (actualPositiveSliceRadiusVariation (z k) (r q k))=r q k)
    simp [actualPositiveSliceRadiusVariation,hk]
  · have hN := actualPositiveSliceRadiusVariation_normSq (z k) hk (r q k) (hU q hq k hk).le
    refine ⟨⟨?_,fun he↦(hk he).elim⟩,fun _↦hN⟩
    intro he
    change actualPositiveSliceRadiusVariation (z k) (r q k)=0 at he
    rw [he,map_zero] at hN
    exact ((hU q hq k hk).ne' hN.symm).elim

#print axioms actualPositiveSliceRadiusVariation_base
#print axioms actualPositiveSliceRadiusVariation_normSq
#print axioms exists_actualPositiveSliceRadiusVariation
end CannasHarness.Chapter28ActualPositiveSliceRadiusVariation
