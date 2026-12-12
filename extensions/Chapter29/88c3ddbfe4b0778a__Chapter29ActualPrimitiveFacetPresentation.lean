import CannasHarness.Chapter29ActualIrredundantFacetRays

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section
open Set Function Module BigOperators
namespace CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29FiniteFacetSupportPolar
open CannasHarness.Chapter29ActualIrredundantFacetRays

variable {K : Type} [Fintype K]

/-- Exact stock real representative of the original ambient integer row. -/
def realRow (a:K→ℤ) : K→ℝ := fun k↦a k

/-- The integer unit readout is carried as actual data, as for a
primitive originally extended to an ambient integral basis. -/
def HasUnitReadout (a:K→ℤ) : Prop :=
  ∃d:K→ℤ,∑k,a k*d k=1

private theorem scaledDot (a b d:K→ℤ) (t:ℝ) (h:realRow b=t•realRow a) :
    ((∑ k,b k*d k : ℤ):ℝ)=t*((∑ k,a k*d k : ℤ):ℝ) := by
  simp only [Int.cast_sum,Int.cast_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  have hk : (b k:ℝ)=t*(a k:ℝ) := congrFun h k
  rw [hk]
  ring

/-- Two actual primitive integer rows on the same positively scaled
real ray agree as integer rows, not just up to a real constant. -/
theorem actualPrimitiveRows_positive_real_scale_is_one (a b:K→ℤ) (t:ℝ) (ht:0<t)
    (ha:HasUnitReadout a) (hb:HasUnitReadout b) (h:realRow b=t•realRow a) :
    t=1∧b=a := by
  obtain ⟨p,hp⟩ := ha
  obtain ⟨q,hq⟩ := hb
  let n : ℤ := ∑ k,b k*p k
  let m : ℤ := ∑ k,a k*q k
  have hn : (n:ℝ)=t := by
    have e := scaledDot a b p t h
    rw [hp,Int.cast_one,mul_one] at e
    exact e
  have hm : (1:ℝ)=t*(m:ℝ) := by
    have e := scaledDot a b q t h
    rw [hq,Int.cast_one] at e
    exact e
  have hnm : n*m=1 := by
    have he : (n:ℝ)*(m:ℝ)=1 := by rw [hn,←hm]
    exact_mod_cast he
  have hnPos : 0<n := by
    have hx : 0<(n:ℝ) := hn.symm ▸ ht
    exact_mod_cast hx
  have hmPos : 0<m := by
    by_contra! hneg
    have hx := mul_nonpos_of_nonneg_of_nonpos hnPos.le hneg
    rw [hnm] at hx
    omega
  have hn1 : n=1 := by
    refine le_antisymm ?_ (by omega)
    calc
      n=n*1 := (mul_one _).symm
      _≤n*m := mul_le_mul_of_nonneg_left (by omega) hnPos.le
      _=1 := hnm
  have ht1 : t=1 := hn.symm.trans (by rw [hn1,Int.cast_one])
  refine ⟨ht1,?_⟩
  funext k
  apply Int.cast_injective (α:=ℝ)
  have hk : (b k:ℝ)=t*(a k:ℝ) := congrFun h k
  rwa [ht1,one_mul] at hk

variable (K)
local notation "D" => ((K→ℝ)→L[ℝ]ℝ)

/-- A genuine finite primitive facet presentation of the same
actual carrier P; the violation points are original geometry. -/
structure ActualPrimitiveFacetPresentation (I:Type) (P:Set D) where
  indices : Finset I
  rows : I→K→ℤ
  bounds : I→ℝ
  carrier : P=finiteHalfspacePolytope (realRow ∘ rows) bounds indices
  witness : ∀i∈indices,∃ y:D,bounds i<y (realRow (rows i))∧
    ∀j∈indices,j≠i→y (realRow (rows j))≤bounds j
  unitReadout : ∀i∈indices,HasUnitReadout (rows i)

variable {K}
variable {I J:Type} {P:Set ((K→ℝ)→L[ℝ]ℝ)}
variable (A : ActualPrimitiveFacetPresentation K I P) (B : ActualPrimitiveFacetPresentation K J P)

def actualPrimitiveFacetNormalBound (i:↥A.indices) : (K→ℤ)×ℝ :=
  (A.rows i.val,A.bounds i.val)

theorem actualPrimitiveFacet_normal_ne_zero (i:I) (hi:i∈A.indices) :
    realRow (A.rows i)≠0 := by
  intro he
  obtain ⟨d,hd⟩ := A.unitReadout i hi
  have hzero (k:K) : A.rows i k=(0:ℤ) := by
    apply Int.cast_injective (α:=ℝ)
    have hk : (A.rows i k:ℝ)=0 := congrFun he k
    simpa only [Int.cast_zero] using hk
  simp only [hzero,zero_mul,Finset.sum_const_zero] at hd
  omega

theorem actualPrimitiveFacetNormalBound_injective :
    Injective (actualPrimitiveFacetNormalBound A) := by
  intro i j e
  by_contra h
  have hji : j.val≠i.val := fun hj↦h (Subtype.ext hj.symm)
  obtain ⟨y,hy,hOther⟩ := A.witness i.val i.property
  have hRows : A.rows i.val=A.rows j.val := congrArg Prod.fst e
  have hBound : A.bounds i.val=A.bounds j.val := congrArg Prod.snd e
  rw [hRows,hBound] at hy
  exact (not_lt_of_ge (hOther j.val j.property hji)) hy

/-- The exact primitive normal and its height are found in the
second presentation, not only a proportional ray. -/
theorem actualPrimitiveFacet_matches_row (x:D)
    (hx:∀i∈A.indices,x (realRow (A.rows i))<A.bounds i) (i:↥A.indices) :
    ∃j:↥B.indices,actualPrimitiveFacetNormalBound A i=actualPrimitiveFacetNormalBound B j := by
  obtain ⟨y,hy,hOther⟩ := A.witness i.val i.property
  obtain ⟨j,hj,t,ht,hVec,hBound⟩ :=
    actualIrredundantFacet_has_matching_positive_row (realRow ∘ A.rows) A.bounds A.indices (realRow ∘ B.rows)
      B.bounds B.indices (A.carrier.symm.trans B.carrier) x y hx i.val i.property hy hOther
      (fun j hj↦actualPrimitiveFacet_normal_ne_zero B j hj)
  obtain ⟨htOne,hRows⟩ := actualPrimitiveRows_positive_real_scale_is_one (A.rows i.val) (B.rows j)
    t ht (A.unitReadout i.val i.property) (B.unitReadout j hj) hVec
  have hBounds' : B.bounds j=A.bounds i.val := by rwa [htOne,one_mul] at hBound
  exact ⟨⟨j,hj⟩,Prod.ext hRows.symm hBounds'.symm⟩

/-- Any two genuine finite irredundant primitive presentations of
the same actual full-dimensional P have the same whole list up to
permutation, with original normals and heights both unchanged.
One actual strict witness for the first presentation suffices. -/
theorem actualPrimitiveFacetPresentations_exact_reindex (x:D)
    (hx:∀i∈A.indices,x (realRow (A.rows i))<A.bounds i) :
    ∃ e:↥A.indices≃↥B.indices,∀i,actualPrimitiveFacetNormalBound A i=actualPrimitiveFacetNormalBound B (e i) := by
  classical
  choose f hf using actualPrimitiveFacet_matches_row A B x hx
  have hi : Injective f := by
    intro i j e
    apply actualPrimitiveFacetNormalBound_injective A
    exact (hf i).trans ((congrArg (actualPrimitiveFacetNormalBound B) e).trans (hf j).symm)
  have hx' : ∀j∈B.indices,x (realRow (B.rows j))<B.bounds j :=
    actualEquivalentFiniteFacets_share_strict_points (realRow ∘ A.rows) A.bounds A.indices
      (realRow ∘ B.rows) B.bounds B.indices (A.carrier.symm.trans B.carrier) x hx
      (fun j hj↦actualPrimitiveFacet_normal_ne_zero B j hj)
  have hs : Surjective f := by
    intro j
    obtain ⟨i,hi⟩ := actualPrimitiveFacet_matches_row B A x hx' j
    exact ⟨i,actualPrimitiveFacetNormalBound_injective B ((hf i).symm.trans hi.symm)⟩
  exact ⟨Equiv.ofBijective f ⟨hi,hs⟩,hf⟩

end CannasHarness.Chapter29ActualPrimitiveFacetPresentation
