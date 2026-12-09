import CannasHarness.CodexAIGCChapter17NativeHodgeFrameIndependence
import CannasHarness.CodexAIGCChapter17NativeKodairaKahlerPoissonObstruction

/-! Literal compact symplectic Kodaira–Thurston manifold with no
compatible Kähler structure, in the exact Euclidean recoding of its real
smooth atlas. This extends the earlier obstruction for one *complex*
atlas to all integrable complex structures on this fixed smooth carrier.
The known odd actual real de Rham H¹ is used, not singular cohomology. -/
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Filter Module MeasureTheory
open scoped ContDiff Manifold Topology

namespace CannasHarness.Smooth.Ch17NativeKodairaAllKahlerObstruction

open Ch15ChartNaturality Ch17HodgeOverlap

section FixedModelChange

variable {P E M : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace P M] [ChartedSpace E M]
  [hP : IsManifold 𝓘(ℝ,P) ∞ M]

include hP

/-- Changing a real atlas by postcomposing every actual chart with the
same continuous linear isomorphism conjugates the transition derivative.
The signed determinant, not only its absolute value, is unchanged. -/
theorem chartTransition_det_postcompose (L : P ≃L[ℝ] E)
    (hchart : ∀ p : M, chartAt E p =
      (chartAt P p).trans L.toHomeomorph.toOpenPartialHomeomorph)
    (p q : M) (y : E) (hy : y ∈ (chartTransition (E := E) p q).source) :
    LinearMap.det (fderiv ℝ (chartTransition (E := E) p q) y).toLinearMap =
      LinearMap.det (fderiv ℝ (chartTransition (E := P) p q) (L.symm y)).toLinearMap := by
  let l := L.toHomeomorph.toOpenPartialHomeomorph
  let c := chartTransition (E:=P) p q
  let d := chartTransition (E:=E) p q
  have hdc : d = l.symm.trans (c.trans l) := by
    unfold d c chartTransition
    rw [hchart p,hchart q,OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm]
    simp only [OpenPartialHomeomorph.trans_assoc,l]
  have hyc : L.symm y ∈ c.source := by
    have hh : y ∈ d.source := hy
    rw [hdc,OpenPartialHomeomorph.trans_source,OpenPartialHomeomorph.trans_source] at hh
    exact hh.2.1
  let A := fderiv ℝ c (L.symm y)
  have hA : HasFDerivAt (c : P → P) A (L.symm y) :=
    ((chartTransition_contDiffAt p q (L.symm y) hyc).differentiableAt (by simp)).hasFDerivAt
  have hI : HasFDerivAt (fun z : E => L.symm z) L.symm.toContinuousLinearMap y :=
    L.symm.toContinuousLinearMap.hasFDerivAt
  have hO : HasFDerivAt (fun z : P => L z) L.toContinuousLinearMap (c (L.symm y)) :=
    L.toContinuousLinearMap.hasFDerivAt
  have hJ : HasFDerivAt (d : E → E)
      (L.toContinuousLinearMap.comp (A.comp L.symm.toContinuousLinearMap)) y := by
    rw [hdc]
    exact hO.comp y (hA.comp y hI)
  change LinearMap.det (fderiv ℝ d y).toLinearMap = LinearMap.det A.toLinearMap
  rw [hJ.fderiv]
  change LinearMap.det ((L.toLinearEquiv : P →ₗ[ℝ] E) ∘ₗ A.toLinearMap ∘ₗ
      (L.symm.toLinearEquiv : E →ₗ[ℝ] P)) = _
  exact LinearMap.det_conj A.toLinearMap L.toLinearEquiv

/-- Positive atlas Jacobians are transported by the actual linear
recoding of charts; positivity of the original atlas is not assumed
for unrelated charts or manufactured from a frame name. -/
theorem positiveAtlas_postcompose_chartAt {n : ℕ}
    (L : P ≃L[ℝ] E) (b : Basis (Fin n) ℝ P) (e : Basis (Fin n) ℝ E)
    (hchart : ∀ p : M, chartAt E p =
      (chartAt P p).trans L.toHomeomorph.toOpenPartialHomeomorph)
    (hb : PositiveAtlas b M) :
    PositiveAtlas e M := by
  intro p q y hy
  rw [chartTransition_det_postcompose L hchart p q y hy]
  apply hb p q (L.symm y)
  rw [chartTransition_source] at hy ⊢
  have hp : (L.symm y) ∈ (chartAt P p).target := by
    have hh := hy.1
    rw [hchart p] at hh
    exact hh.2
  refine ⟨hp,?_⟩
  rw [mem_preimage]
  have hyq := hy.2
  rw [mem_preimage,hchart p,hchart q,OpenPartialHomeomorph.trans_source] at hyq
  exact hyq.1

end FixedModelChange

section LiteralKodaira

open Ch17Kodaira Ch17EuclideanStokes Ch30CouplingNearZero
  Ch30CartanPrincipal Ch17NativeHodgeFrameIndependence Ch30NativeMoser

private def deckProductCoordinates : Real4 ≃ₗ[ℝ] (Fin 4 → ℝ) where
  toFun v := ![v.1.1,v.1.2,v.2.1,v.2.2]
  invFun v := ((v 0,v 1),(v 2,v 3))
  left_inv _ := rfl
  right_inv v := by funext i; fin_cases i <;> rfl
  map_add' u v := by funext i; fin_cases i <;> rfl
  map_smul' t u := by funext i; fin_cases i <;> rfl

private def deckShearLinear (t : ℝ) : Real4 →ₗ[ℝ] Real4 where
  toFun u := ((u.1.1,u.1.2+t*u.2.2),u.2)
  map_add' u v := by
    apply Prod.ext
    · apply Prod.ext
      · rfl
      · change u.1.2+v.1.2+t*(u.2.2+v.2.2) =
          (u.1.2+t*u.2.2)+(v.1.2+t*v.2.2)
        ring
    · rfl
  map_smul' r u := by
    apply Prod.ext
    · apply Prod.ext
      · rfl
      · change r*u.1.2+t*(r*u.2.2) = r*(u.1.2+t*u.2.2)
        ring
    · rfl

private theorem deckShearLinear_det (t : ℝ) : LinearMap.det (deckShearLinear t) = 1 := by
  let F := deckProductCoordinates
  let A := (F : Real4 →ₗ[ℝ] (Fin 4 → ℝ)) ∘ₗ (deckShearLinear t) ∘ₗ
    (F.symm : (Fin 4 → ℝ) →ₗ[ℝ] Real4)
  let I : Matrix (Fin 4) (Fin 4) ℝ := 1
  have hA : LinearMap.toMatrix' A = I.updateRow 1 (I 1 + t • I 3) := by
    ext i j
    rw [LinearMap.toMatrix'_apply]
    fin_cases i <;> fin_cases j <;>
      simp [A,F,deckProductCoordinates,deckShearLinear,I,Matrix.updateRow]
  have hconj : LinearMap.det A = LinearMap.det (deckShearLinear t) :=
    LinearMap.det_conj (deckShearLinear t) F
  rw [← hconj,← LinearMap.det_toMatrix' A,hA,
    Matrix.det_updateRow_add_smul_self I (show (1 : Fin 4) ≠ 3 by decide)]
  exact Matrix.det_one

/-- Each of the actual Γ deck transformations has unit derivative
determinant. Its nonconstant linear term is a single elementary shear
in the (x₁,x₂,y₁,y₂) order, not an abstract positivity assumption. -/
theorem nativeKodaira_deck_fderiv_det_one (g : Gamma) (p : Real4) :
    LinearMap.det (fderiv ℝ g.act p).toLinearMap = 1 := by
  let L := (deckShearLinear (g.d : ℝ)).toContinuousLinearMap
  have hfun : g.act = (fun u : Real4 => L u + g.act 0) := by
    funext u
    apply Prod.ext
    · apply Prod.ext
      · simp [Gamma.act,L,deckShearLinear]
      · change u.1.2+(g.b : ℝ)+(g.d : ℝ)*u.2.2 =
          (u.1.2+(g.d : ℝ)*u.2.2)+(0+(g.b : ℝ)+(g.d : ℝ)*0)
        ring
    · change (u.2.1+(g.d : ℝ),u.2.2+(g.c : ℝ)) =
        (u.2.1+(0+(g.d : ℝ)),u.2.2+(0+(g.c : ℝ)))
      simp
  rw [hfun,(L.hasFDerivAt.add_const (g.act 0)).fderiv]
  exact deckShearLinear_det (g.d : ℝ)

local notation "Q" => OrbitQuotient
local notation "E₄" => L2Coordinates 3
local instance kodairaAllRealChart : ChartedSpace Real4 Q := realChartedSpace
local instance kodairaAllRealManifold : IsManifold I4 ∞ Q := realManifold
local instance kodairaAllEuclideanChart : ChartedSpace E₄ Q := linearRechart (M:=Q) real4EuclideanModel
local instance kodairaAllEuclideanManifold : IsManifold 𝓘(ℝ,E₄) ∞ Q :=
  linearRechart_isManifold (M:=Q) real4EuclideanModel

/-- The original quotient's actual inverse-branch real chart transitions
are locally deck maps, hence preserve orientation. -/
theorem nativeKodaira_real_positiveAtlas (b : Basis (Fin 4) ℝ Real4) :
    PositiveAtlas b Q := by
  intro p q y hy
  let a := chartAt Real4 p
  let c := chartAt Real4 q
  obtain ⟨g,hg⟩ := inverseBranchTransition_eventuallyEq quotientProjection_continuous
    (fun g : Gamma => (Gamma.act_contDiff g).continuous) quotientProjection_eq_iff
    (realChartAt_inverse_eq_projection p) (realChartAt_inverse_eq_projection q) hy
  change 0 < LinearMap.det (fderiv ℝ (a.symm.trans c : OpenPartialHomeomorph Real4 Real4) y).toLinearMap
  rw [hg.fderiv_eq,nativeKodaira_deck_fderiv_det_one]
  norm_num

/-- Positivity on exactly the Euclidean charted space used in the old
degree-one rank comparison, not a different manifold or complex chart. -/
theorem nativeKodaira_euclidean_positiveAtlas : PositiveAtlas (l2Frame 3) Q := by
  let b := (l2Frame 3).map real4EuclideanModel.symm.toLinearEquiv
  exact positiveAtlas_postcompose_chartAt real4EuclideanModel b (l2Frame 3)
    (fun _ => rfl) (nativeKodaira_real_positiveAtlas b)

local instance kodairaAllT2 : T2Space Q := nativeKodaira_quotientT2
local instance kodairaAllConnected : ConnectedSpace Q :=
  quotientProjection_surjective.connectedSpace quotientProjection_continuous
local instance kodairaAllMeasurable : MeasurableSpace Q := borel Q
local instance kodairaAllBorel : BorelSpace Q := ⟨rfl⟩

/-- The actual descended symplectic form pulled through the exact
identity diffeomorphism of the two real coordinate models. Smoothness
and closedness use the canonical chartwise pullback; nondegeneracy
uses the already computed literal inverse-model differential. -/
def nativeKodaira_euclidean_symplectic : SymplecticForm E₄ Q := by
  let f : Q → Q := id
  let L := real4EuclideanModel
  have hf : ContMDiff 𝓘(ℝ,E₄) I4 ∞ f := fun p =>
    (linearRechart_id_derivative L p).1
  let A := Form.pullback (E := E₄) f quotientSymplectic.form
  refine ⟨A,nativePullback_isSmooth _ quotientSymplectic.isSymplectic.1 hf,
    nativeCollarForm_pullback_isClosed _ quotientSymplectic.isSymplectic.1
      quotientSymplectic.isSymplectic.2.1 f hf,?_⟩
  intro p u hu
  change E₄ at u
  have hL : mfderiv 𝓘(ℝ,E₄) I4 f p = L.symm.toContinuousLinearMap :=
    (linearRechart_id_derivative L p).2
  have hz : L.symm u = 0 :=
    quotientSymplectic.isSymplectic.2.2 p (L.symm u) (fun v => by
      change Real4 at v
      let A₀ : Real4 [⋀^Fin 2]→L[ℝ] ℝ := quotientSymplectic.form p
      let D : E₄ →L[ℝ] Real4 := mfderiv 𝓘(ℝ,E₄) I4 f p
      have hv : A₀ (D ∘ ![u,L v]) = 0 := hu (L v)
      rw [show D = L.symm.toContinuousLinearMap from hL] at hv
      have he : L.symm.toContinuousLinearMap ∘ ![u,L v] = ![L.symm u,v] := by
        funext i
        fin_cases i
        · rfl
        · exact L.symm_apply_apply v
      change A₀ ![L.symm u,v] = 0
      exact (congrArg (fun vs : Fin 2 → Real4 => A₀ vs) he).symm.trans hv)
  exact L.symm.injective (hz.trans L.symm.map_zero.symm)

/-- No integrable complex structure on this actual real smooth
Kodaira–Thurston quotient admits a compatible Kähler form. In contrast to
the older fixed-complex-atlas Stokes obstruction, the quantified J is
arbitrary on this very same real smooth model. -/
theorem nativeKodaira_noKahler_anyComplexStructure :
    ¬ ∃ (J : AlmostComplexStructure E₄ Q) (w : SymplecticForm E₄ Q), IsKahler J w := by
  rintro ⟨J,w,hK⟩
  obtain ⟨g,hg⟩ := (almostComplex_isCompatible_iff_exists_compatibleTriple w J).mp hK.compatible
  have hodd : Odd (Module.finrank ℝ (DeRhamCohomology E₄ Q (univ : Set Q) 1)) := by
    rw [kodairaEuclideanRealHOne_finrank]
    decide
  exact nativePositiveAtlasOddDeRhamOne_noKahler (l2Frame 3) nativeKodaira_euclidean_positiveAtlas hodd
    ⟨w,g,J,hK.integrable,hg⟩

/-- The literal original quotient, using its exact Euclidean real
rechart, is a compact symplectic non-Kähler example. -/
theorem nativeKodaira_compact_symplectic_nonKahler :
    CompactSpace Q ∧ Nonempty (SymplecticForm E₄ Q) ∧
      ¬ ∃ (J : AlmostComplexStructure E₄ Q) (w : SymplecticForm E₄ Q), IsKahler J w :=
  ⟨inferInstance,⟨nativeKodaira_euclidean_symplectic⟩,nativeKodaira_noKahler_anyComplexStructure⟩

end LiteralKodaira

end CannasHarness.Smooth.Ch17NativeKodairaAllKahlerObstruction
