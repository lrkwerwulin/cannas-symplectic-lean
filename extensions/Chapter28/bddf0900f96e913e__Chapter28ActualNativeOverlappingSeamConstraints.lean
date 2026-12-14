import CannasHarness.Chapter28ActualNativeProtectedSeams

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 8000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function
open scoped ContDiff Manifold Topology
namespace CannasHarness.Chapter28ActualNativeOverlappingSeamConstraints
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualNativeSaturatedComparisonAlgebra
open CannasHarness.Chapter28ActualNativeComparisonAtlas
open CannasHarness.Chapter28ActualNativeTargetSupportedComposition
open CannasHarness.Chapter28ActualNativeProtectedSeams

variable {G V E F M P:Type} [TopologicalSpace V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace P] [ChartedSpace F P]
local notation "I₀" => 𝓘(ℝ,E)
local notation "I₁" => 𝓘(ℝ,F)
local notation "T" => PartialDiffeomorph I₀ I₁ M P ∞

variable {a:G→M→M} {b:G→P→P} {μ:M→V} {ν:P→V}
  {Ω:Form E M 2} {Λ:Form F P 2}
local notation "Atlas" => ActualNativeComparisonAtlas (E:=E) (F:=F) (M:=M) (P:=P) ℕ a b μ ν Ω Λ
local notation "S" => ActualNativeTargetSupportedGauge (F:=F) (P:=P) b ν Λ

/-- No disjointness is needed to compare TWO available corrections
on their true joint protected seam. They agree there as maps of the
original target, not just as phases on an abstract base. This does
not construct a single extension across both support collars. -/
theorem actualNativeMarkedSeams_agree_on_joint_protected (A:Atlas) (patches:∀j:ℕ,List (ActualNativeMarkedSeam A j)) (k:ℕ) (e:T)
    (he:ActualNativeSaturatedComparison a b μ ν Ω Λ (actualNativeComparisonPrefix A.windows k) e)
    (hOld:ActualNativeProtectedOn A patches k e)
    (L R:ActualNativeMarkedSeam A (k+1)) :
    EqOn L.patch.gauge R.patch.gauge
      (ν ⁻¹' ((actualNativeComparisonPrefix A.windows k∩A.windows (k+1))∩
        ((L.plateau∩R.plateau)∩
          (actualNativeProtectedWindow A patches L.parent∩actualNativeProtectedWindow A patches R.parent)))) := by
  intro y hy
  have hEy : y∈e.target := (he.target_iff y).mpr hy.1.1
  let x := e.symm y
  have hx : e x=y := e.right_inv hEy
  have hμx : μ x=ν y := he.inverse_moment y hEy
  have hNew : x∈(A.arrows (k+1)).source := ((A.checked (k+1)).source_iff x).mpr (hμx.symm ▸ hy.1.2)
  have read (C:ActualNativeMarkedSeam A (k+1)) (hC:ν y∈C.plateau)
      (hs:ν y∈actualNativeProtectedWindow A patches C.parent) : C.patch.gauge y=A.arrows (k+1) x := by
    have hsx : μ x∈actualNativeProtectedWindow A patches C.parent := hμx.symm ▸ hs
    have hc : x∈(A.arrows C.parent).source := ((A.checked C.parent).source_iff x).mpr hsx.1
    have hec : e x=A.arrows C.parent x := hOld C.parent (Nat.le_of_lt_succ C.parent_lt) hsx
    have hcy : A.arrows C.parent x=y := hec.symm.trans hx
    have ht := A.transition_at_shared_source C.parent (k+1) x hc hNew
    exact (congrArg (C.patch.gauge:P→P) hcy.symm).trans
      ((C.transition_eq ⟨hcy.symm ▸ hC,ht.1⟩).trans ht.2)
  exact (read L hy.2.1.1 hy.2.2.1).trans (read R hy.2.1.2 hy.2.2.2).symm

/-- A genuinely attained overlap with no available protected
parent cannot satisfy this finite extension hypothesis. This is
about the given cuts and supports, not an obstruction to other
cover choices or to the classification theorem. -/
theorem not_actualNativeSeamCovers_of_unprotected_point (A:Atlas) (patches:∀j:ℕ,List (ActualNativeMarkedSeam A j)) (k:ℕ) (v:V)
    (hv:v∈range μ∩(actualNativeComparisonPrefix A.windows k∩A.windows (k+1)))
    (hNo:∀i≤k,v∉actualNativeProtectedWindow A patches i) :
    ¬ActualNativeSeamCovers A patches k := by
  intro h
  obtain ⟨C,_,_,hc⟩ := h v hv
  exact hNo C.parent (Nat.le_of_lt_succ C.parent_lt) hc

/-- Even equal nontrivial corrections cannot simply be multiplied
on a common seam. Genuine disjoint-support composition and
gluing locally equal gauges are different constructions. -/
theorem actualNativeAgreeingNontrivialGauges_cannot_double (B C:S) (y:P)
    (hEq:B.gauge y=C.gauge y) (hNon:B.gauge y≠y) :
    (B.actualCompose C).gauge y≠B.gauge y := by
  intro h
  change C.gauge (B.gauge y)=B.gauge y at h
  have h' := congrArg (C.gauge.symm:P→P) (h.trans hEq)
  exact hNon ((C.left_inverse (B.gauge y)).symm.trans (h'.trans (C.left_inverse y)))

#print axioms actualNativeMarkedSeams_agree_on_joint_protected
#print axioms not_actualNativeSeamCovers_of_unprotected_point
#print axioms actualNativeAgreeingNontrivialGauges_cannot_double
end CannasHarness.Chapter28ActualNativeOverlappingSeamConstraints
