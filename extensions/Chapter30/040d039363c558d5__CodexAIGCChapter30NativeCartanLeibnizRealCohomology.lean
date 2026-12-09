import CannasHarness.CodexAIGCChapter30NativeCartanLeibnizRealChain
import CannasHarness.CodexAIGCChapter30NativeCartanPrincipalGradeCohomology

/-! The degree-by-degree genuine real Cartan comparison on the actual
smooth principal bundle. Each homogeneous family has only the finitely
many form/polynomial components allowed by its total degree. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxSynthPendingDepth 5
set_option maxHeartbeats 2200000

noncomputable section
open scoped Manifold ContDiff
open CannasHarness.Smooth

namespace CannasHarness.Smooth.Ch30CartanPrincipal

section Generic
variable {R V J : Type*} [Ring R] [AddCommGroup V] [Module R V] [AddCommGroup J] [Module R J]

/-- A homogeneous family has precisely one possible native form degree. -/
def familyGrade (S : ℕ → Type*) [∀ k, AddCommGroup (S k)] [∀ k, Module R (S k)] (j : ℤ) :
    Submodule R ((k : ℕ) → S k) where
  carrier := {p | ∀ n : ℕ, (n : ℤ) ≠ j → p n = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' {x y} hx hy := by intro n hn; change x n + y n = 0; rw [hx n hn,hy n hn,add_zero]
  smul_mem' r x hx := by intro n hn; change r • x n = 0; rw [hx n hn,smul_zero]

theorem familyGrade_iff {S : ℕ → Type*} [∀ k, AddCommGroup (S k)] [∀ k, Module R (S k)]
    {j : ℤ} {p : (k : ℕ) → S k} :
    p ∈ familyGrade (R := R) S j ↔ ∀ n : ℕ, (n:ℤ) ≠ j → p n = 0 := Iff.rfl

/-- A genuine graded chain equivalence gives a genuine cycle/range quotient equivalence. -/
def actualDegreeHEquivOfChain (g : ℤ → Submodule R V) (h : ℤ → Submodule R J)
    (d : V →ₗ[R] V) (c : J →ₗ[R] J) (hd : ∀ x, d (d x)=0) (hc : ∀ x, c (c x)=0)
    (gd : DDegree g d) (gc : DDegree h c)
    (l : V ≃ₗ[R] J) (hl : ∀ x, c (l x) = l (d x)) (hg : ∀ i x, l x ∈ h i ↔ x ∈ g i)
    (j : ℤ) : actualDegreeH g d hd gd j ≃ₗ[R] actualDegreeH h c hc gc j := by
  have hr : ∀ x, d (l.symm x) = l.symm (c x) := by
    intro x
    apply l.injective
    rw [LinearEquiv.apply_symm_apply, ← hl, LinearEquiv.apply_symm_apply]
  have hrG : ∀ i x, x ∈ h i → l.symm x ∈ g i := by
    intro i x hx
    apply (hg i (l.symm x)).mp
    rwa [LinearEquiv.apply_symm_apply]
  let I := mapActualDegreeH g h d c hd hc gd gc l.toLinearMap hl (fun i x hx => (hg i x).mpr hx) j
  let P := mapActualDegreeH h g c d hc hd gc gd l.symm.toLinearMap hr hrG j
  refine { I with invFun := P, left_inv := ?_, right_inv := ?_ }
  · intro q
    refine Submodule.Quotient.induction_on _ q (fun a => ?_)
    change P (I (Submodule.Quotient.mk a)) = _
    dsimp only [I,P]
    rw [mapActualDegreeH_mk,mapActualDegreeH_mk]
    congr 1
    apply Subtype.ext
    exact l.symm_apply_apply _
  · intro q
    refine Submodule.Quotient.induction_on _ q (fun a => ?_)
    change I (P (Submodule.Quotient.mk a)) = _
    dsimp only [I,P]
    rw [mapActualDegreeH_mk,mapActualDegreeH_mk]
    congr 1
    apply Subtype.ext
    exact l.apply_symm_apply _

end Generic

variable {E F M B : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [TopologicalSpace B] [ChartedSpace F B] [IsManifold 𝓘(ℝ,F) ∞ B]
  {a : NativeCircleAction E M}

abbrev realFormsGrade (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] := familyGrade (R:=ℝ) (fun n => ↥(nativeSmoothForms (E:=E) (M:=M) n))

abbrev invariantRealFormsGrade (a : NativeCircleAction E M) :=
  familyGrade (R:=ℝ) (fun n => ↥(nativeInvariantSmoothForms a n))

theorem realFormFamilyD_raises :
    DDegree (realFormsGrade E M) (realFormFamilyD (E:=E) (M:=M)) := by
  intro j x hx
  change ∀ n : ℕ, (n:ℤ) ≠ j+1 → realFormFamilyD x n = 0
  intro n hn
  cases n with
  | zero => rfl
  | succ n =>
    change nativeSmoothD n (x n) = 0
    have h : x n = 0 := hx n (by omega)
    rw [h,map_zero]

variable (P : NativeCircleProjection (F := F) a B) (H : P.SectionsSmoothOnOpen)
  (θ : NativeCircleConnection a)

theorem realPrincipalCurvature_raises :
    ∀ j x, x ∈ realFormsGrade F B j → realPrincipalCurvature P H θ x ∈ realFormsGrade F B (j+2) := by
  intro j x hx
  change ∀ n : ℕ, (n:ℤ) ≠ j+2 → realPrincipalCurvature P H θ x n = 0
  intro n hn
  cases n with
  | zero => rfl
  | succ n =>
    cases n with
    | zero => rfl
    | succ n =>
      change nativeSmoothWedgeTwo ⟨P.descendedCurvature θ, P.descendedCurvature_isSmooth H θ⟩ (x n) = 0
      have h : x n = 0 := hx n (by omega)
      rw [h,map_zero]

theorem nativeRealSplitFamily_degree_iff (u v : RealFormFamily F B) (j : ℤ) :
    nativeRealSplitFamily P H θ (u,v) ∈ invariantRealFormsGrade a j ↔
      u ∈ realFormsGrade F B j ∧ v ∈ realFormsGrade F B (j-1) := by
  change (∀ n : ℕ, (n:ℤ) ≠ j → nativeRealSplitFamily P H θ (u,v) n = 0) ↔
    (∀ n : ℕ, (n:ℤ) ≠ j → u n = 0) ∧ (∀ n : ℕ, (n:ℤ) ≠ j-1 → v n = 0)
  constructor
  · intro hx
    constructor
    · intro n hn
      cases n with
      | zero =>
        apply (nativeSmoothSplitZeroEquiv P H).injective
        rw [map_zero]
        exact hx 0 hn
      | succ n =>
        have he : nativeSmoothSplitEquiv P θ H n (u (n+1), v n) = 0 := hx (n+1) hn
        have h := (nativeSmoothSplitEquiv P θ H n).injective (he.trans (map_zero _).symm)
        exact congrArg Prod.fst h
    · intro n hn
      have he : nativeSmoothSplitEquiv P θ H n (u (n+1),v n) = 0 := hx (n+1) (by omega)
      have h := (nativeSmoothSplitEquiv P θ H n).injective (he.trans (map_zero _).symm)
      exact congrArg Prod.snd h
  · rintro ⟨hu,hv⟩ n hn
    cases n with
    | zero =>
      change nativeSmoothSplitZeroEquiv P H (u 0) = 0
      rw [hu 0 hn,map_zero]
    | succ n =>
      change nativeSmoothSplitEquiv P θ H n (u (n+1),v n) = 0
      rw [hu (n+1) hn,hv n (by omega)]
      exact map_zero _

/-- Actual polynomial form degree plus twice the exponent. -/
abbrev nativeRealCartanGrade :=
  polyGrade (invariantRealFormsGrade a)

theorem nativeRealCartanSplit_grade_iff (p : SplitCartan (RealFormFamily F B)) (j : ℤ) :
    nativeRealCartanSplitEquiv P H θ p ∈ nativeRealCartanGrade (a:=a) j ↔
      p ∈ splitGrade (realFormsGrade F B) j := by
  rcases p with ⟨u,v⟩
  change (∀ n : ℕ, nativeRealSplitFamily P H θ (u n,v n) ∈ invariantRealFormsGrade a (j-2*(n:ℤ))) ↔
    (u ∈ polyGrade (realFormsGrade F B) j ∧ v ∈ polyGrade (realFormsGrade F B) (j-1))
  have he (n : ℕ) : j-2*(n:ℤ)-1 = j-1-2*(n:ℤ) := by omega
  constructor
  · intro h
    exact ⟨fun n => ((nativeRealSplitFamily_degree_iff P H θ _ _ _).mp (h n)).1,
      fun n => he n ▸ ((nativeRealSplitFamily_degree_iff P H θ _ _ _).mp (h n)).2⟩
  · rintro ⟨hu,hv⟩ n
    exact (nativeRealSplitFamily_degree_iff P H θ _ _ _).mpr ⟨hu n,(he n).symm ▸ hv n⟩

include P H θ in
theorem nativeRealCartan_raises : DDegree (nativeRealCartanGrade (a:=a)) nativeRealCartanD := by
  intro j u hu
  obtain ⟨p,rfl⟩ := (nativeRealCartanSplitEquiv P H θ).surjective u
  have hp := (nativeRealCartanSplit_grade_iff P H θ p j).mp hu
  rw [nativeRealCartanSplit_chain]
  apply (nativeRealCartanSplit_grade_iff P H θ _ _).mpr
  exact splitD_raises_grade _ _ _ realFormFamilyD_raises (realPrincipalCurvature_raises P H θ) j hp

/-- The genuine real cohomology comparison, with the actual Cartan d
on actual invariant smooth form polynomials. -/
def nativeRealCartanHEquiv (j : ℤ) :
    actualDegreeH (realFormsGrade F B) realFormFamilyD realFormFamilyD_squared realFormFamilyD_raises j ≃ₗ[ℝ]
      actualDegreeH (nativeRealCartanGrade (a:=a)) nativeRealCartanD
        (nativeRealCartanD_squared P H θ) (nativeRealCartan_raises P H θ) j :=
  (splitCartanDegreeHEquiv _ _ _ realFormFamilyD_squared (realPrincipalCurvature_commutes P H θ)
    realFormFamilyD_raises (realPrincipalCurvature_raises P H θ) j).trans
    (actualDegreeHEquivOfChain _ _ _ _ _ _ _ _
      (nativeRealCartanSplitEquiv P H θ) (nativeRealCartanSplit_chain P H θ)
      (fun i p => nativeRealCartanSplit_grade_iff P H θ p i) j)

/-- The cochain inclusion is literally projection pullback, with
constant polynomial and no vertical connection term. -/
theorem nativeRealCartan_inclusion_constant (x : RealFormFamily F B) :
    nativeRealCartanSplitEquiv P H θ (splitIncl (R := ℝ) x) =
      Finsupp.single 0 (nativeRealSplitFamily P H θ (x,0)) := by
  apply Finsupp.ext
  intro n
  change splitPolyEquiv (nativeRealSplitFamilyEquiv P H θ) (splitIncl (R := ℝ) x) n = _
  rw [splitPolyEquiv_apply_point, splitIncl_apply]
  by_cases hn : n = 0
  · subst n
    simp [nativeRealSplitFamilyEquiv]
  · have h₁ : Finsupp.single 0 x n = 0 := Finsupp.single_eq_of_ne hn
    have h₂ : Finsupp.single 0 (nativeRealSplitFamily P H θ (x,0)) n = 0 :=
      Finsupp.single_eq_of_ne hn
    rw [h₁,h₂]
    exact map_zero _

def nativeRealCartanBaseCycle (j : ℤ)
    (x : degreeCycles (realFormsGrade F B) realFormFamilyD j) :
    degreeCycles (nativeRealCartanGrade (a:=a)) nativeRealCartanD j :=
  ⟨nativeRealCartanSplitEquiv P H θ (splitIncl (R := ℝ) x.val),
    ⟨(nativeRealCartanSplit_grade_iff P H θ _ _).mpr
      (splitIncl_pres_grade _ _ x.property.1),
      by
        change nativeRealCartanD (nativeRealCartanSplitEquiv P H θ (splitIncl (R := ℝ) x.val)) = 0
        have he : realFormFamilyD x.val = 0 := x.property.2
        rw [nativeRealCartanSplit_chain, splitIncl_chain, he, map_zero, map_zero]⟩⟩

/-- The proved cohomology isomorphism is induced by the specified
geometric inclusion on closed representatives. -/
theorem nativeRealCartanHEquiv_mk (j : ℤ)
    (x : degreeCycles (realFormsGrade F B) realFormFamilyD j) :
    nativeRealCartanHEquiv P H θ j (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (nativeRealCartanBaseCycle P H θ j x) := by
  rfl

end CannasHarness.Smooth.Ch30CartanPrincipal
