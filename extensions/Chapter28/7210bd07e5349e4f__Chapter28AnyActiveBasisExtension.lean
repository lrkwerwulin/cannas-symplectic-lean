import CannasHarness.Chapter28VertexActiveSupportBasis
import CannasHarness.Chapter28ActiveFaceVertex

/-! Actual active support families at arbitrary q extend to one full
basis of the ORIGINAL period lattice. All-active vertex exhaustion and
an actual compact active face, not an assumed active-list extension,
are the two inputs proved in this new stage. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
noncomputable section
open Set Module
namespace CannasHarness.Chapter28AnyActiveBasisExtension
open CannasHarness.Chapter28MinimalHalfspaceSelection
open CannasHarness.Chapter28SelectedIntegralSurjectivity
open CannasHarness.Chapter28VertexActiveSupportBasis
open CannasHarness.Chapter28ActiveFaceVertex
variable {D I J : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [FiniteDimensional ℝ D] [Fintype J] [DecidableEq J]
  (Gamma : AddSubgroup D) (normal : I→Gamma) (bounds : I→ℝ)
  (P : Set (D→L[ℝ]ℝ))

/-- Exact local moment-cone data already supplied by the original
geometric lane: a full carrier germ and literal covector evaluation
on an actual basis of the same Gamma. No active-support list appears. -/
structure ActualOriginalIntegralOrthantGerm (p : D→L[ℝ]ℝ) where
  basis : Basis J ℤ Gamma
  coordinates : (D→L[ℝ]ℝ)≃L[ℝ](J→ℝ)
  pairing : ∀j x,x (basis j).val=coordinates x j
  neighborhood : Set (D→L[ℝ]ℝ)
  open_neighborhood : IsOpen neighborhood
  vertex_mem : p∈neighborhood
  carrier_germ : ∀x∈neighborhood,x∈P ↔ ∀j,coordinates (x-p) j≤0

/-- The output remembers an actual ORIGINAL vertex, one whole original
period basis, and an injective choice of basis positions for EVERY
selected active support at q. -/
structure ActualActiveNormalsBasisExtension (s : Finset I) (q : D→L[ℝ]ℝ) where
  vertex : D→L[ℝ]ℝ
  vertex_extreme : vertex∈P.extremePoints ℝ
  basis : Basis J ℤ Gamma
  active_at_vertex : ∀i∈s,q (normal i).val=bounds i→vertex (normal i).val=bounds i
  indexEmbedding : (actualActiveSupportIndices Gamma normal bounds s q) ↪ J
  normal_value : ∀i,normal i.val=basis (indexEmbedding i)

variable (S : ActualIrredundantHalfspaceSelection (actualOriginalNormalEvaluation Gamma normal) bounds P)
  (hCompact : IsCompact P) (q : D→L[ℝ]ℝ) (hq : q∈P)
  (hPrim : ∀i∈S.indices,∀k : ℤ,∀v : Gamma,normal i=k•v→IsUnit k)
  (hCharts : ∀p∈P.extremePoints ℝ,
    Nonempty (ActualOriginalIntegralOrthantGerm (J := J) Gamma P p))

include hCompact hq hPrim hCharts in
/-- An actual construction for arbitrary q. Its active face is first
shown to contain an actual original vertex; the COMPLETE active list
there is then exhausted by one actual Gamma basis. -/
theorem exists_actual_active_normals_basis_extension :
    Nonempty (ActualActiveNormalsBasisExtension (J := J) Gamma normal bounds P S.indices q) := by
  classical
  obtain ⟨p,hp,hActive⟩ := actual_active_supports_extend_to_original_vertex
    (actualOriginalNormalEvaluation Gamma normal) bounds P S q hCompact hq
  obtain ⟨A⟩ := hCharts p hp
  let f := actualSelectedIntegralBasisIndex Gamma normal bounds P S A.basis A.coordinates A.pairing
    p A.neighborhood A.open_neighborhood A.vertex_mem A.carrier_germ hPrim
  have hChoose (i : actualActiveSupportIndices Gamma normal bounds S.indices q) :
      ∃j : J,(f j).val=i.val := by
    have hi := (mem_actualActiveSupportIndices Gamma normal bounds S.indices q i.val).mp i.property
    have hpAct : p (normal i.val).val=bounds i.val := hActive i.val hi.1 hi.2
    exact actual_vertex_active_support_exhaustion Gamma normal bounds P S A.basis A.coordinates A.pairing
      p A.neighborhood A.open_neighborhood A.vertex_mem A.carrier_germ hPrim i.val hi.1 hpAct
  choose e he using hChoose
  have heInj : Function.Injective e := by
    intro i k hik
    apply Subtype.ext
    exact (he i).symm.trans ((congrArg (fun j : J ↦ (f j).val) hik).trans (he k))
  refine ⟨⟨p,hp,A.basis,?_,⟨e,heInj⟩,?_⟩⟩
  · intro i hi hqi
    exact hActive i hi hqi
  · intro i
    change normal i.val=A.basis (e i)
    rw [← he i]
    exact actualSelectedIntegralBasisIndex_value Gamma normal bounds P S A.basis A.coordinates A.pairing
      p A.neighborhood A.open_neighborhood A.vertex_mem A.carrier_germ hPrim (e i)

/-- Chosen concrete extension; every field is proved above from the
actual compact carrier and local integral cone data. -/
def actualActiveNormalsBasisExtension :
    ActualActiveNormalsBasisExtension (J := J) Gamma normal bounds P S.indices q :=
  Classical.choice (exists_actual_active_normals_basis_extension Gamma normal bounds P S hCompact q hq hPrim hCharts)

omit [FiniteDimensional ℝ D] [Fintype J] [DecidableEq J] in
/-- Native Z-linear independence of the full actual active family. -/
theorem actual_active_normal_family_linearlyIndependent (s : Finset I) (q : D→L[ℝ]ℝ)
    (A : ActualActiveNormalsBasisExtension (J := J) Gamma normal bounds P s q) :
    LinearIndependent ℤ (fun i : actualActiveSupportIndices Gamma normal bounds s q ↦ normal i.val) := by
  have h := A.basis.linearIndependent.comp A.indexEmbedding A.indexEmbedding.injective
  have hfn : (fun i : actualActiveSupportIndices Gamma normal bounds s q ↦ normal i.val)=
      A.basis ∘ A.indexEmbedding := funext (fun i ↦ A.normal_value i)
  rw [hfn]
  exact h

include hCompact hq hCharts in
/-- Raw finite-H entry with zero/redundant original constraints allowed.
No selected family and no arbitrary-q active extension is supplied. -/
theorem exists_raw_finite_halfspace_active_basis_extension [Fintype I]
    (hP : P={x | ∀i,x (normal i).val≤bounds i})
    (hPrimitive : ∀i,normal i≠0→∀k : ℤ,∀v : Gamma,normal i=k•v→IsUnit k) :
    let S0 := actualIrredundantHalfspaceSelection (actualOriginalNormalEvaluation Gamma normal) bounds P hP
    Nonempty (ActualActiveNormalsBasisExtension (J := J) Gamma normal bounds P S0.indices q) := by
  let S0 := actualIrredundantHalfspaceSelection (actualOriginalNormalEvaluation Gamma normal) bounds P hP
  have hqLe : ∀i,q (normal i).val≤bounds i := by rw [hP] at hq;exact hq
  have hPrim0 : ∀i∈S0.indices,∀k : ℤ,∀v : Gamma,normal i=k•v→IsUnit k := by
    intro i hi
    apply hPrimitive i
    intro h0
    obtain ⟨w,_,hw⟩ := S0.independent_violation i hi
    have hle := hqLe i
    change bounds i<w (normal i).val at hw
    rw [h0] at hle hw
    change q (0 : D)≤bounds i at hle
    change bounds i<w (0 : D) at hw
    rw [map_zero] at hle hw
    exact (not_lt_of_ge hle) hw
  exact exists_actual_active_normals_basis_extension Gamma normal bounds P S0 hCompact q hq hPrim0 hCharts

end CannasHarness.Chapter28AnyActiveBasisExtension
