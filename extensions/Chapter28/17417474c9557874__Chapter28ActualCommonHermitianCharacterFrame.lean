import CannasHarness.Chapter28ActualUnitaryRealSelfAdjointParts
import CannasHarness.Chapter28ActualNativeHermitianCharacter

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 8000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
namespace CannasHarness.Chapter28ActualCommonHermitianCharacterFrame
open CannasHarness.Chapter28NativeHermitianCoreFromCompatible
open CannasHarness.Chapter28NativeComplexModuleFromJ
open CannasHarness.Chapter28ActualCommonRealSelfAdjoint
open CannasHarness.Chapter28ActualUnitaryRealSelfAdjointParts
open CannasHarness.Chapter28ActualNativeHermitianCharacter

variable {H E:Type} [CommGroup H] [TopologicalSpace H]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A genuinely constructed full basis of shared complex eigenvectors,
with circle characters that are group homomorphisms for the whole
commuting action, not for a finite generating list only. The generic
statement permits repeated characters and disconnected groups. -/
theorem exists_actualCommonHermitianCharacterFrame (P:NativeCompatibleHermitianData E)
    (R:H→*(E≃ₗ[ℝ]E))
    (hB:∀(h:H)(x y:E),P.B (R h x) (R h y)=P.B x y)
    (hJ:∀(h:H)(x:E),R h (P.J x)=P.J (R h x))
    (hCont:∀x:E,Continuous (fun h:H↦R h x)) :
    letI : Module ℂ E := nativeJComplexModule P.J P.square_neg
    ∃(ι:Type)(b:Basis ι ℂ E)(φ:ι→H→ₜ*Circle),
      Finite ι ∧ ∀(i:ι)(h:H),R h (b i)=(φ i h:ℂ) • b i := by
  letI : Module ℂ E := nativeJComplexModule P.J P.square_neg
  letI : IsScalarTower ℝ ℂ E := nativeJComplexScalarTower P.J P.square_neg
  letI : FiniteDimensional ℂ E := Module.Finite.of_restrictScalars_finite ℝ ℂ E
  let g := actualCompatibleCoreBilin P
  let F := actualUnitaryRealParts P R
  have hG : ∀x y:E,g x y=g y x := P.compatible_symmetric
  have hP : ∀x:E,x≠0→0<g x x := P.compatible_positive
  have hS : ∀(i:H⊕H)(x y:E),g (F i x) y=g x (F i y) :=
    actualUnitaryRealParts_selfAdjoint P R hB hJ
  have hC (i j:H⊕H) (x:E) : F i (F j x)=F j (F i x) :=
    DFunLike.congr_fun (actualUnitaryRealParts_compose P R hJ i j).eq x
  have hSpan := actualCommonRealEigenvectors_span g F hG hP hS hC
  let S : Set E := {x:E|∀h:H,∃z:ℂ,R h x=z • x}
  have hInc : Submodule.span ℝ {x:E|ActualCommonRealEigenvector F x}≤
      (Submodule.span ℂ S).restrictScalars ℝ := by
    refine Submodule.span_le.mpr ?_
    intro x hx
    exact Submodule.subset_span (actualUnitaryRealParts_complexEigenvector P R x hx)
  have hCS : (⊤:Submodule ℂ E)≤Submodule.span ℂ S := by
    intro x _
    apply hInc
    rw [hSpan]
    exact Submodule.mem_top
  let b := Basis.ofSpan hCS
  have hEach (i) : b i∈S := Basis.ofSpan_subset hCS ⟨i,rfl⟩
  let Q : H→*(E≃ₗ[ℂ]E) :=
    { toFun:=fun h↦nativeComplexLinearEquivOfCommutes P.J P.square_neg (R h) (hJ h)
      map_one':=by
        apply LinearEquiv.ext
        intro x
        change R 1 x=x
        rw [map_one]
        rfl
      map_mul':=by
        intro h k
        apply LinearEquiv.ext
        intro x
        change R (h*k) x=R h (R k x)
        rw [map_mul]
        rfl }
  have hLift (h:H) (x:E) : Q h x=R h x := rfl
  have hχ (i) : ∃φ:H→ₜ*Circle,∀h:H,R h (b i)=(φ h:ℂ) • b i := by
    have hPI (h:H) : P.B (Q h (b i)) (P.J (Q h (b i)))=P.B (b i) (P.J (b i)) := by
      rw [hLift,←hJ h,hB h]
    exact exists_actualNativeHermitianLineCharacter P (b i) (b.ne_zero i) Q (hEach i) hPI (hCont (b i))
  choose φ hp using hχ
  exact ⟨_,b,φ,Module.Finite.finite_basis b,hp⟩

omit [FiniteDimensional ℝ E] in
/-- A faithful actual full action yields a faithful tuple of the
constructed characters, without assuming they are distinct or that
the phase image is already onto. -/
theorem actualHermitianCharacterFrame_tuple_injective (P:NativeCompatibleHermitianData E)
    (R:H→*(E≃ₗ[ℝ]E)) (hi:Injective R)
    (hJ:∀(h:H)(x:E),R h (P.J x)=P.J (R h x)) :
    letI : Module ℂ E := nativeJComplexModule P.J P.square_neg
    ∀{ι:Type}(b:Basis ι ℂ E)(φ:ι→H→ₜ*Circle),
      (∀(i:ι)(h:H),R h (b i)=(φ i h:ℂ) • b i) →
      Injective (fun (h:H)(i:ι)↦φ i h) := by
  letI : Module ℂ E := nativeJComplexModule P.J P.square_neg
  intro ι b φ hφ h k he
  apply hi
  let U (h:H) := nativeComplexLinearEquivOfCommutes P.J P.square_neg (R h) (hJ h)
  have hU : (U h).toLinearMap=(U k).toLinearMap := by
    apply b.ext
    intro i
    change R h (b i)=R k (b i)
    have hh : φ i h=φ i k := congrFun he i
    exact (hφ i h).trans ((congrArg (fun z:Circle↦(z:ℂ) • b i) hh).trans (hφ i k).symm)
  apply LinearEquiv.ext
  intro x
  exact DFunLike.congr_fun hU x

#print axioms exists_actualCommonHermitianCharacterFrame
#print axioms actualHermitianCharacterFrame_tuple_injective
end CannasHarness.Chapter28ActualCommonHermitianCharacterFrame
