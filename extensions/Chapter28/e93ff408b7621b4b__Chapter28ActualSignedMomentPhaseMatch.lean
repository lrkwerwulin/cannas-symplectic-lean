import CannasHarness.Chapter28ActualFullPhasePeriodReadout
import CannasHarness.Chapter29FiniteFacetPrimitiveBasis

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section
open Set Function Module BigOperators
namespace CannasHarness.Chapter28ActualSignedMomentPhaseMatch
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Chapter28ActualFullPhasePeriodReadout
open CannasHarness.Chapter28PositiveIntegralBasisTransition
open CannasHarness.Chapter29FiniteFacetSupportPolar
open CannasHarness.Chapter29FiniteFacetPrimitiveBasis

variable {N I J K A M : Type} [Fintype N] [Fintype I] [Fintype J] [Fintype K]
local notation "ℤ₀" => realIntegerLatticePoint
local notation "exp₀" => actualTorusPeriodization

private def integralPhaseCast : (N→ℤ)→ₗ[ℤ](N→ℝ) where
  toFun := ℤ₀
  map_add' x y := by
    funext i
    exact Int.cast_add (x i) (y i)
  map_smul' r x := by
    funext i
    change ((r*x i:ℤ):ℝ)=r•(x i:ℝ)
    rw [Int.cast_mul,zsmul_eq_mul]

omit [Fintype N] in
private theorem integralPhaseCast_injective : Injective (ℤ₀ : (N→ℤ)→(N→ℝ)) := by
  intro x y h
  funext i
  exact Int.cast_injective (α:=ℝ) (congrFun h i)

variable (B : Basis (I⊕J) ℤ (N→ℤ))
variable (R : Basis (I⊕J) ℝ (N→ℝ)) (hR : ∀ j,ℤ₀ (B j)=R j)
variable (ν : A→(N→ℝ)) (c : A→ℝ) (s : Finset A) (idx : I→A)
local notation "n" => (fun i:I↦B (Sum.inl i))

include hR in
/-- The ambient complementary basis need NOT consist of polytope
rows. The actual support sees only the complete active subfamily;
all arbitrary complementary lattice coefficients must vanish. -/
private theorem supportCoordinate_readout (x:(N→ℝ)→L[ℝ]ℝ) (hx:x∈finiteHalfspacePolytope ν c s)
    (hRow:∀i:I,R (Sum.inl i)=ν (idx i))
    (hCover:∀a∈s,x (ν a)=c a→a∈range idx)
    (w:N→ℤ) (hW:∀ y:(N→ℝ)→L[ℝ]ℝ,y∈finiteHalfspacePolytope ν c s→y (ℤ₀ w)≤x (ℤ₀ w)) :
    (∀i:I,0≤B.repr w (Sum.inl i)) ∧ (∀j:J,B.repr w (Sum.inr j)=0) := by
  classical
  have hP := (nativeFinite_support_iff_directionPolar ν c s x hx (ℤ₀ w)).mp hW
  have hNeg (k:I⊕J) : 0≤R.coord k (ℤ₀ w) := by
    let d : (N→ℝ)→L[ℝ]ℝ := (R.coord k).toContinuousLinearMap
    have hD (i:I) : 0≤d (ν (idx i)) := by
      rw [←hRow]
      change 0≤R.coord k (R (Sum.inl i))
      rw [Basis.coord_apply,Basis.repr_self_apply]
      split <;> norm_num
    have he := hP (-d) (by
      intro a ha he
      obtain ⟨i,rfl⟩ := hCover a ha he
      exact neg_nonpos.mpr (hD i))
    exact neg_nonpos.mp he
  have hZero (j:J) : R.coord (Sum.inr j) (ℤ₀ w)=0 := by
    let d : (N→ℝ)→L[ℝ]ℝ := (R.coord (Sum.inr j)).toContinuousLinearMap
    have hp := hP d (by
      intro a ha he
      obtain ⟨i,rfl⟩ := hCover a ha he
      rw [←hRow]
      change R.coord (Sum.inr j) (R (Sum.inl i))≤0
      simp [Basis.coord_apply])
    exact le_antisymm hp (hNeg _)
  have hC (k:I⊕J) : R.coord k (ℤ₀ w)=(B.repr w k:ℝ) :=
    actualIntegralBasis_realCoordinate integralPhaseCast B R hR w k
  refine ⟨fun i↦?_,fun j↦?_⟩
  · have hi := hNeg (Sum.inl i)
    rw [hC] at hi
    exact_mod_cast hi
  · have hj := hZero j
    rw [hC] at hj
    exact_mod_cast hj

private def activeIntegralRead : (N→ℤ)→ₗ[ℤ](I→ℤ) :=
  LinearMap.pi (fun i↦B.coord (Sum.inl i))

omit [Fintype N] [Fintype J] in
private theorem activeIntegralRead_basis (i:I) :
    activeIntegralRead B (n i)=(Pi.basisFun ℤ I) i := by
  classical
  funext j
  change B.coord (Sum.inl j) (B (Sum.inl i))=((Pi.basisFun ℤ I) i) j
  rw [Basis.coord_apply,Basis.repr_self_apply]
  by_cases h:i=j
  · subst j
    simp [Pi.basisFun_apply]
  · simp [h,Pi.basisFun_apply]

private def activeIntegralBuild : (I→ℤ)→ₗ[ℤ](N→ℤ) :=
  (Pi.basisFun ℤ I).constr ℤ n

omit [Fintype N] in
private theorem activeIntegralBuild_read (v:N→ℤ) (hz:∀j:J,B.repr v (Sum.inr j)=0) :
    activeIntegralBuild B (activeIntegralRead B v)=v := by
  classical
  calc
    _ = ∑ i:I,B.repr v (Sum.inl i)•B (Sum.inl i) := by
      unfold activeIntegralBuild
      rw [Basis.constr_apply_fintype]
      simp only [Basis.equivFun_apply,Pi.basisFun_repr]
      rfl
    _ = ∑ j:I⊕J,B.repr v j•B j := by
      rw [Fintype.sum_sum_type]
      simp [hz]
    _ = v := B.sum_repr v

variable (H:Subgroup (N→Circle)) (χ:H≃*(K→Circle))
variable (U : (K→ℝ)→ₗ[ℝ](N→ℝ)) (Uℤ : (K→ℤ)→ₗ[ℤ](N→ℤ))
variable (hCal:ActualFullPhaseCalibration H χ U) (hInt:∀a:K→ℤ,U (ℤ₀ a)=ℤ₀ (Uℤ a))
variable (μ : M→((N→ℝ)→L[ℝ]ℝ)) (p:M)
variable (hImage : range μ=finiteHalfspacePolytope ν c s)
local notation "Qɪ" => Pi.basisFun ℤ I
local notation "Qᴋ" => Pi.basisFun ℤ K
local notation "x" => μ p

include hR hCal hInt hImage in
/-- From the signed native circle support test and the actual
maximum-implied active lines, derive the primitive permutation and
the phase of every active line in the SAME embedded original H.
No original moment cone germ or supplied matching is assumed. -/
theorem actualSignedMoment_matches_primitivePhases [DecidableEq K]
    (hIdx:∀i:I,idx i∈s) (hAct:∀i:I,x (ν (idx i))=c (idx i))
    (hRow:∀i:I,R (Sum.inl i)=ν (idx i))
    (hCover:∀a∈s,x (ν a)=c a→a∈range idx)
    (hLine:∀i:I,∀ t:ℝ,exp₀ (t•ℤ₀ (n i))∈H)
    (hSigned:∀ a:K→ℤ,
      (∀q:M,μ q (ℤ₀ (Uℤ a))≤x (ℤ₀ (Uℤ a))) ↔ ∀ k:K,0≤a k) :
    ∃ e:I≃K,
      (∀i:I,n i=Uℤ (Qᴋ (e i))) ∧
      ∀i:I,∀t:ℝ,χ (⟨exp₀ (t•ℤ₀ (n i)),hLine i t⟩:H)=
        Pi.mulSingle (M:=fun _:K↦Circle) (e i) (Circle.exp (2*Real.pi*t)) := by
  classical
  have hAtP : x∈finiteHalfspacePolytope ν c s := hImage ▸ mem_range_self p
  have hRead (i:I) : ∃a:K→ℤ,Uℤ a=n i ∧
      ∀t:ℝ,χ (⟨exp₀ (t•ℤ₀ (n i)),hLine i t⟩:H)=exp₀ (t•ℤ₀ a) := by
    obtain ⟨a,⟨ha,hphase⟩,_⟩ := actualFullPhase_integralLine_readout H χ U hCal (n i) (hLine i)
    rw [hInt] at ha
    exact ⟨a,integralPhaseCast_injective ha,hphase⟩
  choose a ha hphase using hRead
  have hPos (i:I)(k:K) : 0≤ a i k := by
    apply (hSigned (a i)).mp
    intro q
    have hq : μ q∈finiteHalfspacePolytope ν c s := hImage ▸ mem_range_self q
    rw [ha,hR,hRow,hAct]
    exact hq (idx i) (hIdx i)
  let W (k:K) := Uℤ (Qᴋ k)
  have hSupp (k:K) (y:(N→ℝ)→L[ℝ]ℝ) (hy:y∈finiteHalfspacePolytope ν c s) : y (ℤ₀ (W k))≤x (ℤ₀ (W k)) := by
    obtain ⟨q,rfl⟩ : y∈range μ := hImage.symm ▸ hy
    refine (hSigned (Qᴋ k)).mpr (fun z↦?_) q
    simp only [Pi.basisFun_apply,Pi.single_apply]
    split <;> norm_num
  have hReadW (k:K) := supportCoordinate_readout B R hR ν c s idx x hAtP hRow hCover (W k) (hSupp k)
  have hPrem : Injective Uℤ := by
    intro b d h
    have hw : U (ℤ₀ b)=U (ℤ₀ d) := by rw [hInt,hInt,h]
    exact integralPhaseCast_injective ((actualFullPhase_rateMap_injective H χ U hCal) hw)
  let am : (I→ℤ)→ₗ[ℤ](K→ℤ) := (Qɪ).constr ℤ a
  let bm : (K→ℤ)→ₗ[ℤ](I→ℤ) := (activeIntegralRead B).comp Uℤ
  have haM (i:I) : am (Qɪ i)=a i := (Qɪ).constr_basis ℤ a i
  have hc : Uℤ.comp am=activeIntegralBuild B := by
    apply (Qɪ).ext
    intro i
    change Uℤ (am (Qɪ i))=(Qɪ).constr ℤ n (Qɪ i)
    rw [haM,ha,Basis.constr_basis]
  have hInv₁ : bm.comp am=LinearMap.id := by
    apply (Qɪ).ext
    intro i
    change activeIntegralRead B (Uℤ (am (Qɪ i)))=Qɪ i
    rw [haM,ha,activeIntegralRead_basis]
  have hInv₂ : am.comp bm=LinearMap.id := by
    apply (Qᴋ).ext
    intro k
    change am (bm (Qᴋ k))=Qᴋ k
    apply hPrem
    have he := congrArg (fun L:(I→ℤ)→ₗ[ℤ](N→ℤ)↦L (bm (Qᴋ k))) hc
    exact he.trans (activeIntegralBuild_read B (W k) (hReadW k).2)
  let T : (I→ℤ)≃ₗ[ℤ](K→ℤ) := LinearEquiv.ofLinear am bm hInv₂ hInv₁
  let C : Basis I ℤ (K→ℤ) := (Qɪ).map T
  have hCa (i:I) : C i=a i := haM i
  obtain ⟨e,he⟩ := positiveIntegralBasis_exact_reindex (Qᴋ) C
    (fun k i↦by rw [hCa,Pi.basisFun_repr]; exact hPos i k)
    (fun i k↦by
      change ((Qɪ).repr (bm (Qᴋ k)) i)≥0
      rw [Pi.basisFun_repr]
      exact (hReadW k).1 i)
  have hZ (i:I) : a i=Qᴋ (e i) := (hCa i).symm.trans (he i)
  refine ⟨e,fun i↦(ha i).symm.trans (congrArg Uℤ (hZ i)),?_⟩
  intro i t
  rw [hphase,hZ]
  funext k
  by_cases hk:k=e i
  · subst k
    simp [realIntegerLatticePoint,actualTorusPeriodization,periodOneCircle,Pi.basisFun_apply]
  · simp [realIntegerLatticePoint,actualTorusPeriodization,periodOneCircle,Pi.basisFun_apply,hk]

end CannasHarness.Chapter28ActualSignedMomentPhaseMatch

