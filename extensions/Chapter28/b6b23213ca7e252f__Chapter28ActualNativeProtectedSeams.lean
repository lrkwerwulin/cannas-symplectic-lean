import CannasHarness.Chapter28ActualNativeIncumbentAttachment
import CannasHarness.Chapter28ActualNativeComparisonAtlas

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 9500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function
open scoped ContDiff Manifold Topology
namespace CannasHarness.Chapter28ActualNativeProtectedSeams
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualNativeSaturatedComparisonAlgebra
open CannasHarness.Chapter28ActualNativeComparisonAtlas
open CannasHarness.Chapter28ActualNativeTargetSupportedComposition
open CannasHarness.Chapter28ActualNativeIncumbentAttachment

variable {G V E F M P:Type} [TopologicalSpace V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace P] [ChartedSpace F P]
local notation "I₀" => 𝓘(ℝ,E)
local notation "I₁" => 𝓘(ℝ,F)
local notation "T" => PartialDiffeomorph I₀ I₁ M P ∞
variable {a:G→M→M} {b:G→P→P} {μ:M→V} {ν:P→V}
  {Ω:Form E M 2} {Λ:Form F P 2}
local notation "Atlas" => ActualNativeComparisonAtlas (E:=E) (F:=F) (M:=M) (P:=P) ℕ a b μ ν Ω Λ
local notation "SupportGauge" => ActualNativeTargetSupportedGauge (F:=F) (P:=P) b ν Λ

/-- The retained plateau represents the native transition from an
earlier original comparison to the new one. The equality is only
required on the actual native source of that transition. -/
structure ActualNativeMarkedSeam (A:Atlas) (j:ℕ) where
  parent : ℕ
  parent_lt : parent<j
  patch : SupportGauge
  plateau : Set V
  plateau_in_support : plateau⊆patch.physicalSupport
  transition_eq : EqOn patch.gauge (A.transition parent j)
    (ν ⁻¹' plateau∩(A.transition parent j).source)

def actualNativeComparisonPrefix (W:ℕ→Set V) : ℕ→Set V
  | 0 => W 0
  | k+1 => actualNativeComparisonPrefix W k∪W (k+1)

omit [TopologicalSpace V] in
theorem actualNativeComparisonPrefix_of_le (W:ℕ→Set V) {i k:ℕ} (hi:i≤k) :
    W i⊆actualNativeComparisonPrefix W k := by
  induction k with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero hi
    exact fun _ hv↦hv
  | succ k ih =>
    rcases Nat.lt_or_eq_of_le hi with h|rfl
    · exact fun _ hv↦Or.inl (ih (Nat.le_of_lt_succ h) hv)
    · exact fun _ hv↦Or.inr hv

def actualNativeAttachmentGauge (A:Atlas) (patches:∀j:ℕ,List (ActualNativeMarkedSeam A j)) (k:ℕ) : SupportGauge :=
  actualTargetGaugeProduct (b:=b) (ν:=ν) (Λ:=Λ) ((patches k).map (fun p:ActualNativeMarkedSeam A k↦p.patch))

def actualNativeProtectedWindow (A:Atlas) (patches:∀j:ℕ,List (ActualNativeMarkedSeam A j)) (k:ℕ) : Set V :=
  A.windows k\(actualNativeAttachmentGauge A patches k).physicalSupport

/-- All possible overlap values are the actual attained moments
of the old prefix and the next window, not all points of an
abstract intersection in the physical ambient vector space. -/
def ActualNativeSeamCovers (A:Atlas) (patches:∀j:ℕ,List (ActualNativeMarkedSeam A j)) (k:ℕ) : Prop :=
  ∀v∈range μ∩(actualNativeComparisonPrefix A.windows k∩A.windows (k+1)),
    ∃p∈patches (k+1), v∈p.plateau ∧ v∈actualNativeProtectedWindow A patches p.parent

def ActualNativeSeamDisjoint (A:Atlas) (patches:∀j:ℕ,List (ActualNativeMarkedSeam A j)) (j:ℕ) : Prop :=
  ((patches j).map (fun p:ActualNativeMarkedSeam A j↦p.patch)).Pairwise
    (fun B C:SupportGauge↦Disjoint B.physicalSupport C.physicalSupport)

def ActualNativeProtectedOn (A:Atlas) (patches:∀j:ℕ,List (ActualNativeMarkedSeam A j)) (k:ℕ) (e:T) : Prop :=
  ∀i≤k,EqOn e (A.arrows i) (μ ⁻¹' actualNativeProtectedWindow A patches i)

/-- Perform an actual attachment from local isolated seam data.
Separate seam pieces may come from DIFFERENT earlier arrows; each
point sees its own verified native gauge, the other factors are
stationary on that physical fiber. No compatibility of unrelated
non-disjoint supports is inferred. -/
theorem exists_actualNativeProtectedSeamStep (A:Atlas) (patches:∀j:ℕ,List (ActualNativeMarkedSeam A j)) (k:ℕ) (e:T)
    (he:ActualNativeSaturatedComparison a b μ ν Ω Λ (actualNativeComparisonPrefix A.windows k) e)
    (hProtected:ActualNativeProtectedOn A patches k e)
    (hD:ActualNativeSeamDisjoint A patches (k+1)) (hCover:ActualNativeSeamCovers A patches k) :
    ∃g:T,ActualNativeSaturatedComparison a b μ ν Ω Λ (actualNativeComparisonPrefix A.windows (k+1)) g ∧
      EqOn g e e.source ∧
      EqOn g ((actualNativeAttachmentGauge A patches (k+1)).gauge.symm∘A.arrows (k+1))
        (A.arrows (k+1)).source ∧
      ActualNativeProtectedOn A patches (k+1) g := by
  let B := actualNativeAttachmentGauge A patches (k+1)
  have hf := A.checked (k+1)
  have hSeam : EqOn (B.gauge∘e) (A.arrows (k+1)) (e.source∩(A.arrows (k+1)).source) := by
    intro x hx
    have hx₀ := (he.source_iff x).mp hx.1
    have hx₁ := (hf.source_iff x).mp hx.2
    obtain ⟨p,hP,hV,hOld⟩ := hCover _ ⟨mem_range_self x,hx₀,hx₁⟩
    have hPparent : p.parent≤k := Nat.le_of_lt_succ p.parent_lt
    have hxe : e x=A.arrows p.parent x := hProtected p.parent hPparent hOld
    have hxp : x∈(A.arrows p.parent).source := ((A.checked p.parent).source_iff x).mpr hOld.1
    have hpMatch := A.transition_at_shared_source p.parent (k+1) x hxp hx.2
    have hν : ν (A.arrows p.parent x)=μ x := (A.checked p.parent).physical_moment x hxp
    have hv : ν (A.arrows p.parent x)∈p.plateau := hν.symm ▸ hV
    have hB : B.gauge (A.arrows p.parent x)=p.patch.gauge (A.arrows p.parent x) :=
      actualTargetGaugeProduct_eq_of_disjoint _ hD _ (List.mem_map.mpr ⟨p,hP,rfl⟩)
        _ (p.plateau_in_support hv)
    exact (congrArg (B.gauge:P→P) hxe).trans
      (hB.trans ((p.transition_eq ⟨hv,hpMatch.1⟩).trans hpMatch.2))
  obtain ⟨g,hg,hOld,hNew,hOff,_,_⟩ := exists_actualNativeIncumbentAttachment e (A.arrows (k+1)) he hf B hSeam
  refine ⟨g,hg,hOld,hNew,?_⟩
  intro i hi x hx
  rcases Nat.lt_or_eq_of_le hi with hk|rfl
  · have hn : i≤k := Nat.le_of_lt_succ hk
    have het : x∈e.source := (he.source_iff x).mpr
      (actualNativeComparisonPrefix_of_le A.windows hn hx.1)
    exact (hOld het).trans (hProtected i hn hx)
  · exact hOff ⟨(hf.source_iff x).mpr hx.1,hx.2⟩

#print axioms exists_actualNativeProtectedSeamStep
end CannasHarness.Chapter28ActualNativeProtectedSeams
