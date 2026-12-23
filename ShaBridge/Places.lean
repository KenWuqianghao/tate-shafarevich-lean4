import ShaBridge.Target
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.Topology.Algebra.UniformRing

/-!
# Completions along an isomorphism of number fields

For `e : K ≃+* k` and a place `v` of `k`, the completion of `K` at the induced place maps to the
completion of `k` at `v`. The two fields can live in different universes.
-/

noncomputable section

open NumberField IsDedekindDomain UniformSpace

namespace ShaBridge

universe u w

variable {K : Type u} {k : Type w} [Field K] [Field k]

section Extend

variable {A B C : Type*} [Ring A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
  [Ring C] [UniformSpace C] [IsUniformAddGroup C] [IsTopologicalRing C] [CompleteSpace C]
  [T0Space C]

lemma exists_extend (f : A →+* C) (hf : Continuous f) :
    ∃ g : Completion A →+* C, ∀ a : A, g a = f a := by
  have hu : UniformContinuous f :=
    uniformContinuous_addMonoidHom_of_continuous (f := f.toAddMonoidHom) hf
  have hi : IsUniformInducing (Completion.coeRingHom : A →+* Completion A) :=
    Completion.isUniformInducing_coe A
  exact ⟨IsDenseInducing.extendRingHom hi Completion.denseRange_coe hu,
    fun a => IsDenseInducing.extend_eq (hi.isDenseInducing Completion.denseRange_coe) hf a⟩

end Extend

lemma infinite_hom (e : K →+* k) (v : InfinitePlace k) :
    ∃ b : (v.comap e).Completion →+* v.Completion,
      ∀ x : K, b (algebraMap K _ x) = algebraMap k _ (e x) := by
  let f : WithAbs (v.comap e).1 →+* v.Completion :=
    (algebraMap k v.Completion).comp (e.comp (WithAbs.equiv _).toRingHom)
  have hf : Isometry f := by
    exact AddMonoidHomClass.isometry_of_norm f fun x => InfinitePlace.Completion.norm_coe ..
  obtain ⟨g, hg⟩ := exists_extend f hf.continuous
  exact ⟨g.comp (InfinitePlace.Completion.equiv (v.comap e)).toRingHom,
    fun x => hg (WithAbs.toAbs _ x)⟩

section Finite

variable [NumberField K] [NumberField k] (e : K ≃+* k) (v : HeightOneSpectrum (𝓞 k))

/-- The prime of `K` under `v`. -/
def primeComap : HeightOneSpectrum (𝓞 K) where
  asIdeal := v.asIdeal.comap (RingOfIntegers.mapRingEquiv e)
  isPrime := inferInstance
  ne_bot h := v.ne_bot <| by
    apply Ideal.comap_injective_of_surjective _ (RingOfIntegers.mapRingEquiv e).surjective
    rw [h]
    exact (Ideal.comap_bot_of_injective _ (RingOfIntegers.mapRingEquiv e).injective).symm

lemma intValuation_comap (x : 𝓞 K) :
    (primeComap e v).intValuation x =
      v.intValuation (RingOfIntegers.mapRingEquiv e x) := by
  let E := RingOfIntegers.mapRingEquiv e
  have key (n : ℕ) : (primeComap e v).intValuation x ≤ WithZero.exp (-(n : ℤ)) ↔
      v.intValuation (E x) ≤ WithZero.exp (-(n : ℤ)) := by
    rw [HeightOneSpectrum.intValuation_le_pow_iff_mem,
      HeightOneSpectrum.intValuation_le_pow_iff_mem]
    change x ∈ (v.asIdeal.comap E) ^ n ↔ _
    rw [← Ideal.map_symm, ← Ideal.map_pow, Ideal.map_symm, Ideal.mem_comap]
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hE : E x ≠ 0 := by simpa using hx
  exact le_antisymm
    (((key _).mpr (v.intValuation_if_neg hE).le).trans (v.intValuation_if_neg hE).ge)
    (((key _).mp ((primeComap e v).intValuation_if_neg hx).le).trans
      ((primeComap e v).intValuation_if_neg hx).ge)

lemma valuation_comap (x : K) :
    (primeComap e v).valuation K x = v.valuation k (e x) := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 K) x
  have h (c : 𝓞 K) : e (algebraMap (𝓞 K) K c) =
      algebraMap (𝓞 k) k (RingOfIntegers.mapRingEquiv e c) := rfl
  rw [map_div₀, map_div₀, map_div₀, h, h, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap, intValuation_comap, intValuation_comap]

lemma finite_hom :
    ∃ b : (primeComap e v).adicCompletion K →+* v.adicCompletion k,
      ∀ x : K, b (algebraMap K _ x) = algebraMap k _ (e x) := by
  let f₀ : WithVal ((primeComap e v).valuation K) →+* WithVal (v.valuation k) :=
    WithVal.map _ _ e.toRingHom
  have hf₀ : Continuous f₀ := by
    refine continuous_of_continuousAt_zero f₀ ?_
    rw [ContinuousAt, map_zero]
    intro s hs
    obtain ⟨γ, hγ⟩ := Valued.mem_nhds_zero.mp hs
    obtain ⟨y, hy⟩ := MonoidWithZeroHom.ValueGroup₀.restrict₀_surjective _ γ.1
    let z : WithVal ((primeComap e v).valuation K) := WithVal.toVal _ (e.symm y.ofVal)
    have hv (x) : Valued.v (f₀ x) = Valued.v x := (valuation_comap e v x.ofVal).symm
    have hz : f₀ z = y := congrArg (WithVal.toVal _) (e.apply_symm_apply _)
    have hy' : Valued.v.restrict y = γ.1 := hy
    have hz0 : Valued.v.restrict z ≠ 0 := by
      rw [Ne, Valuation.restrict_eq_zero_iff, ← hv, hz, ← Valuation.restrict_eq_zero_iff, hy']
      exact γ.ne_zero
    refine Filter.mem_map.mpr (Valued.mem_nhds_zero.mpr ⟨Units.mk0 _ hz0, fun x hx => hγ ?_⟩)
    have hx' : Valued.v x < Valued.v z := (Valuation.restrict_lt_iff _).mp hx
    change Valued.v.restrict (f₀ x) < γ.1
    rw [← hy', Valuation.restrict_lt_iff, hv, ← hz, hv]
    exact hx'
  obtain ⟨g, hg⟩ := exists_extend (Completion.coeRingHom.comp f₀)
    ((Completion.continuous_coe _).comp hf₀)
  exact ⟨((HeightOneSpectrum.adicCompletion.equiv k v).symm.toRingHom.comp g).comp
    (HeightOneSpectrum.adicCompletion.equiv K _).toRingHom, fun x =>
      congrArg HeightOneSpectrum.adicCompletion.ofCompletion (hg (WithVal.toVal _ x))⟩

end Finite

end ShaBridge
