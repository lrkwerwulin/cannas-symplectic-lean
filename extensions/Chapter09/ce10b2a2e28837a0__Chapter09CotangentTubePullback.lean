import CannasHarness.Chapter09CanonicalZeroSection
import CannasHarness.Chapter08WeinsteinRelativeComplete
import CannasHarness.Chapter09CompactLagrangianTube
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Bundle
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch09CotangentTubePullback
open Ch08NativeSymplecticPullback Ch09OpenAmbientDerivative Ch09CanonicalZeroSection
section PullbackComposition
variable {E F G X Y Z : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [TopologicalSpace X] [ChartedSpace E X]
  [TopologicalSpace Y] [ChartedSpace F Y]
  [TopologicalSpace Z] [ChartedSpace G Z] {k : ℕ}

theorem native_pullback_comp (f : X→Y) (g : Y→Z) (A : Form G Z k) (x : X)
    (hf : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,F) f x)
    (hg : MDifferentiableAt 𝓘(ℝ,F) 𝓘(ℝ,G) g (f x)) :
    Form.pullback (E := E) f (Form.pullback (E := F) g A) x=
      Form.pullback (E := E) (g ∘ f) A x := by
  unfold Form.pullback
  rw [mfderiv_comp x hg hf]
  apply ContinuousAlternatingMap.ext
  intro vs
  rfl
end PullbackComposition

variable {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)
local notation "IC" => 𝓘(ℝ,CotangentModel F)
local notation "C" => CotangentBundle F N
local instance : IsManifold IC ∞ C := Ch02Cotangent.cotangent_manifold

def tubeOpen (e : PartialDiffeomorph IC IE C M ∞) : TopologicalSpace.Opens C:=⟨e.source,e.open_source⟩
def tubeMap (e : PartialDiffeomorph IC IE C M ∞) : tubeOpen e→M:=fun x=>e x

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem tubeMap_smooth (e : PartialDiffeomorph IC IE C M ∞) :
    ContMDiff IC IE ∞ (tubeMap e) := by
  intro x
  exact (e.contMDiffOn_toFun.contMDiffAt (e.open_source.mem_nhds x.property)).comp x
    contMDiff_subtype_val.contMDiffAt

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem tubeMap_mfderiv (e : PartialDiffeomorph IC IE C M ∞) (p : tubeOpen e) :
    (mfderiv IC IE (tubeMap e) p : CotangentModel F→L[ℝ]E)=mfderiv IC IE e (p:C) := by
  have h:=mfderiv_comp p (e.mdifferentiableAt (by simp) p.property)
    (subtype_hasMFDerivAt (tubeOpen e) p).mdifferentiableAt
  rw [subtype_mfderiv] at h
  apply ContinuousLinearMap.ext
  intro u
  exact congrArg (fun A : CotangentModel F→L[ℝ]E=>A u) h

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem tubeMap_invertible (e : PartialDiffeomorph IC IE C M ∞) (p : tubeOpen e) :
    (show CotangentModel F→L[ℝ]E from mfderiv IC IE (tubeMap e) p).IsInvertible := by
  rw [tubeMap_mfderiv]
  exact ⟨(e.isLocalDiffeomorphAt IC IE ∞ p.property).mfderivToContinuousLinearEquiv (by simp),rfl⟩

/-- A genuinely symplectic form on the TRUE open tubular domain,
not a globally symplectic form asserted for a local ambient map. -/
def tubePullback (e : PartialDiffeomorph IC IE C M ∞) (w : SymplecticForm E M) :
    SymplecticForm (CotangentModel F) (tubeOpen e):=
  symplecticPullback (tubeMap e) (tubeMap_smooth e) (tubeMap_invertible e) w

theorem tubePullback_form (e : PartialDiffeomorph IC IE C M ∞) (w : SymplecticForm E M)
    (p : tubeOpen e) :
    (tubePullback e w).form p=Form.pullback (E := CotangentModel F) e w.form (p:C) := by
  change (w.form (e (p:C))).compContinuousLinearMap (mfderiv IC IE (tubeMap e) p)=_
  rw [tubeMap_mfderiv]
  rfl

variable [T2Space M]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- The actual tube source is Hausdorff because its actual native
open-subset diffeomorphism embeds it into the original Hausdorff M.
This assumes no artificial topology on the cotangent total space. -/
theorem tubeOpen_t2 (e : PartialDiffeomorph IC IE C M ∞) : T2Space (tubeOpen e) :=
  (Ch09IntrinsicCompactTube.openSubsetDiffeomorph IC IE e).toHomeomorph.symm.t2Space

variable [CompactSpace N]

def tubeZero (e : PartialDiffeomorph IC IE C M ∞) (hz : ∀ p : N,zero p∈e.source) : N→tubeOpen e :=
  lift (tubeOpen e) zero hz

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [CompactSpace N] in
theorem tubeZero_smooth (e : PartialDiffeomorph IC IE C M ∞) (hz : ∀ p : N,zero p∈e.source) :
    ContMDiff IF IC ∞ (tubeZero e hz) := lift_smooth (tubeOpen e) zero hz zero_smooth

def tubeZeroSubmanifold (e : PartialDiffeomorph IC IE C M ∞) (hz : ∀ p : N,zero p∈e.source) :
    ClosedSubmanifold F N (CotangentModel F) (tubeOpen e) := by
  letI : T2Space (tubeOpen e):=tubeOpen_t2 e
  refine { inclusion:=tubeZero e hz,closedEmbedding:=⟨?_,?_,?_⟩ }
  · exact lift_isImmersion (tubeOpen e) zero hz ⟨zero_smooth,zero_injective_derivative⟩
  · intro p q hpq
    exact congrArg Bundle.TotalSpace.proj (congrArg Subtype.val hpq)
  · intro K hK
    exact (hK.isClosed.preimage (tubeZero_smooth e hz).continuous).isCompact

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- Restriction of the genuine canonical -d lambda remains Lagrangian
on the original zero section lifted to the actual tube source. -/
theorem canonical_tube_zero_lagrangian (e : PartialDiffeomorph IC IE C M ∞)
    (hz : ∀ p : N,zero p∈e.source) :
    IsLagrangianSubmanifold (restrict (tubeOpen e) (canonicalSymplectic (F := F) (N := N)))
      (tubeZeroSubmanifold e hz) := by
  refine ⟨?_,?_⟩
  · funext p
    change ((restrict (tubeOpen e) canonicalSymplectic).form (tubeZero e hz p)).compContinuousLinearMap _=0
    rw [restrict_form]
    have hd : (mfderiv IF IC (tubeZero e hz) p : F→L[ℝ]CotangentModel F)=
        (mfderiv IF IC (zero (F := F) (N := N)) p : F→L[ℝ]CotangentModel F) :=
      lift_mfderiv_eq (tubeOpen e) zero hz zero_smooth p
    change (show Ch13RawTwoFormPairing.TwoForm (CotangentModel F) from
      canonicalCotangentForm (E := F) (M := N) (zero p)).compContinuousLinearMap
      (show F→L[ℝ]CotangentModel F from mfderiv IF IC (tubeZero e hz) p)=0
    rw [hd]
    exact congrFun (zero_pullback_canonical (F := F) (N := N)) p
  · change 2*Module.finrank ℝ F=Module.finrank ℝ (F×StrongDual ℝ F)
    rw [Module.finrank_prod,Ch08RelativeSymplecticFrames.finrank_strongDual]
    omega

/-- Exact original embedding equation, differentiated by the native
chain rule, proves that the OTHER actual form is Lagrangian too. -/
theorem original_tube_zero_lagrangian (S : ClosedSubmanifold F N E M)
    (w : SymplecticForm E M) (hLag : IsLagrangianSubmanifold w S)
    (e : PartialDiffeomorph IC IE C M ∞) (hz : ∀ p : N,zero p∈e.source)
    (he : ∀ p : N,e (zero p)=S.inclusion p) :
    IsLagrangianSubmanifold (tubePullback e w) (tubeZeroSubmanifold e hz) := by
  refine ⟨?_,?_⟩
  · funext p
    have hcomp : tubeMap e ∘ tubeZero e hz=S.inclusion:=funext he
    have h:=native_pullback_comp (tubeZero e hz) (tubeMap e) w.form p
      ((tubeZero_smooth e hz).mdifferentiableAt (by simp))
      ((tubeMap_smooth e).mdifferentiableAt (by simp))
    rw [hcomp] at h
    exact h.trans (congrFun hLag.1 p)
  · change 2*Module.finrank ℝ F=Module.finrank ℝ (F×StrongDual ℝ F)
    rw [Module.finrank_prod,Ch08RelativeSymplecticFrames.finrank_strongDual]
    omega

#print axioms native_pullback_comp
#print axioms tubeMap_smooth
#print axioms tubeMap_mfderiv
#print axioms tubeMap_invertible
#print axioms tubePullback
#print axioms tubePullback_form
#print axioms tubeOpen_t2
#print axioms tubeZero_smooth
#print axioms tubeZeroSubmanifold
#print axioms canonical_tube_zero_lagrangian
#print axioms original_tube_zero_lagrangian
end CannasHarness.Smooth.Ch09CotangentTubePullback
