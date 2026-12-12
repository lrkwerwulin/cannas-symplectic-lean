import CannasHarness.Chapter09WeinsteinCotangentEndpoint
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Bundle
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch09WeinsteinCotangentOpen
open Ch09CanonicalZeroSection Ch09CotangentTubePullback Ch09WeinsteinCotangentEndpoint
open Ch08NativeSymplecticPullback Ch09OpenAmbientDerivative
variable {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N] [CompactSpace N]
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)
local notation "IC" => 𝓘(ℝ,CotangentModel F)
local notation "B" => CotangentModel F
local notation "C" => CotangentBundle F N
local instance : IsManifold IC ∞ C:=Ch02Cotangent.cotangent_manifold

omit [FiniteDimensional ℝ F] [T2Space M] [CompactSpace N] in
/-- True native open-subset tensor pullback agrees with the ambient
partial map on its actual source. Both restricted inclusion derivatives
are genuinely the identity in their original tangent models. -/
theorem open_pullback_value (e : PartialDiffeomorph IC IE C M ∞) (w : SymplecticForm E M)
    (q : (⟨e.source,e.open_source⟩ : TopologicalSpace.Opens C)) :
    Form.pullback (E := B) (Ch09IntrinsicCompactTube.openSubsetDiffeomorph IC IE e)
      (restrict (⟨e.target,e.open_target⟩ : TopologicalSpace.Opens M) w).form q=
      Form.pullback (E := B) e w.form (q:C) := by
  let U : TopologicalSpace.Opens C:=⟨e.source,e.open_source⟩
  let V : TopologicalSpace.Opens M:=⟨e.target,e.open_target⟩
  let ψ:=Ch09IntrinsicCompactTube.openSubsetDiffeomorph IC IE e
  have hψ : MDifferentiableAt IC IE ψ q:=ψ.contMDiff.mdifferentiableAt (by simp)
  have hV : MDifferentiableAt IE IE (Subtype.val : V→M) (ψ q):=
    (subtype_hasMFDerivAt V (ψ q)).mdifferentiableAt
  have hU : MDifferentiableAt IC IC (Subtype.val : U→C) q:=
    (subtype_hasMFDerivAt U q).mdifferentiableAt
  have h₁ : (mfderiv IC IE (fun x : U=>(ψ x:M)) q : B→L[ℝ]E)=
      mfderiv IC IE ψ q := by
    have h:=mfderiv_comp q hV hψ
    rw [subtype_mfderiv] at h
    exact h
  have h₂ : (mfderiv IC IE (fun x : U=>(ψ x:M)) q : B→L[ℝ]E)=
      mfderiv IC IE e (q:C) := by
    have h:=mfderiv_comp q (e.mdifferentiableAt (by simp) q.property) hU
    rw [subtype_mfderiv] at h
    exact h
  change ((restrict V w).form (ψ q)).compContinuousLinearMap (mfderiv IC IE ψ q)=_
  rw [restrict_form]
  change (show Ch13RawTwoFormPairing.TwoForm E from w.form (e (q:C))).compContinuousLinearMap
    (show B→L[ℝ]E from mfderiv IC IE ψ q)=_
  rw [←h₁,h₂]
  rfl

/-- The EXACT geometric original9.3 conclusion uses native smooth
inverse maps BETWEEN real open neighborhoods, not a total ambient
map into a potentially empty cotangent bundle. Canonical form is
literally the accepted source's -d tautologicalForm. -/
def OriginalWeinsteinCotangentOpen (S : ClosedSubmanifold F N E M)
    (w : SymplecticForm E M) : Prop :=
  ∃ (U : TopologicalSpace.Opens C) (V : TopologicalSpace.Opens M)
    (hz : ∀ p : N,zero p∈U) (_ : ∀ p : N,S.inclusion p∈V)
    (φ : U≃ₘ⟮IC,IE⟯V),
    (∀ p : N,(φ ⟨zero p,hz p⟩ : M)=S.inclusion p) ∧
    ∀ q : U,Form.pullback (E := B) φ (restrict V w).form q=
      (restrict U (canonicalSymplectic (F := F) (N := N))).form q

/-- Cannas original Weinstein tubular neighborhood Theorem9.3,
INCLUDING EMPTY compact Lagrangians. Actual canonical cotangent zero
section, actual9.1/9.2 tube, actual two native Lagrangian forms and
actual8.4 construct the symplectomorphism. No tube, comparison,
primitive, flow, map, or inverse is assumed; ambient M need not be
compact. There is no Nonempty source hypothesis in this main theorem. -/
theorem weinstein_cotangent_theorem_9_3 [SigmaCompactSpace M]
    (S : ClosedSubmanifold F N E M) (w : SymplecticForm E M)
    (hLag : IsLagrangianSubmanifold w S) : OriginalWeinsteinCotangentOpen S w := by
  rcases isEmpty_or_nonempty N with hN | hN
  · letI:=hN
    refine ⟨⊥,⊥,(fun p=>isEmptyElim p),(fun p=>isEmptyElim p),
      Ch09EmptyTubeRepresentation.empty_open_diffeomorph (F := B) (N := C) (E := E) (M := M),
      (fun p=>isEmptyElim p),?_⟩
    intro q
    exact q.property.elim
  · letI:=hN
    obtain ⟨r,hr,hPB⟩:=exists_weinstein_cotangent_partial S w hLag
    let U : TopologicalSpace.Opens C:=⟨r.source,r.open_source⟩
    let V : TopologicalSpace.Opens M:=⟨r.target,r.open_target⟩
    let φ:=Ch09IntrinsicCompactTube.openSubsetDiffeomorph IC IE r
    refine ⟨U,V,(fun p=>(hr p).1),(fun p=>(hr p).2.1),φ,(fun p=>(hr p).2.2),?_⟩
    intro q
    rw [open_pullback_value r w q,restrict_form]
    exact hPB q q.property

/-- Explicit actual inverse identities for original9.3, still EMPTY
inclusive and with no whole ambient cotangent inverse fiction. -/
theorem weinstein_cotangent_native_inverse [SigmaCompactSpace M]
    (S : ClosedSubmanifold F N E M) (w : SymplecticForm E M)
    (hLag : IsLagrangianSubmanifold w S) :
    ∃ (U : TopologicalSpace.Opens C) (V : TopologicalSpace.Opens M)
      (hz : ∀ p : N,zero p∈U) (_ : ∀ p : N,S.inclusion p∈V)
      (φ : U≃ₘ⟮IC,IE⟯V),
      (∀ p : N,(φ ⟨zero p,hz p⟩ : M)=S.inclusion p) ∧
      (∀ q : U,Form.pullback (E := B) φ (restrict V w).form q=
        (restrict U (canonicalSymplectic (F := F) (N := N))).form q) ∧
      (∀ q : U,φ.symm (φ q)=q) ∧ (∀ y : V,φ (φ.symm y)=y) := by
  obtain ⟨U,V,hz,hi,φ,hFix,hPB⟩:=weinstein_cotangent_theorem_9_3 S w hLag
  exact ⟨U,V,hz,hi,φ,hFix,hPB,φ.symm_apply_apply,φ.apply_symm_apply⟩

/-- The original neighborhood map is a true native
symplectomorphism of the actual restricted canonical/original forms. -/
theorem weinstein_cotangent_symplectomorphism [SigmaCompactSpace M]
    (S : ClosedSubmanifold F N E M) (w : SymplecticForm E M)
    (hLag : IsLagrangianSubmanifold w S) :
    ∃ (U : TopologicalSpace.Opens C) (V : TopologicalSpace.Opens M)
      (hz : ∀ p : N,zero p∈U) (_ : ∀ p : N,S.inclusion p∈V)
      (φ : U≃ₘ⟮IC,IE⟯V),
      (∀ p : N,(φ ⟨zero p,hz p⟩ : M)=S.inclusion p) ∧
      IsSymplectomorphism (restrict U (canonicalSymplectic (F := F) (N := N)))
        (restrict V w) φ := by
  obtain ⟨U,V,hz,hi,φ,hFix,hPB⟩:=weinstein_cotangent_theorem_9_3 S w hLag
  refine ⟨U,V,hz,hi,φ,hFix,?_⟩
  funext q
  exact hPB q

#print axioms weinstein_cotangent_symplectomorphism
#print axioms open_pullback_value
#print axioms weinstein_cotangent_theorem_9_3
#print axioms weinstein_cotangent_native_inverse
end CannasHarness.Smooth.Ch09WeinsteinCotangentOpen
