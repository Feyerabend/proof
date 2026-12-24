# Sammanfattning på svenska

Arkivet innehåller maskinkontrollerade bevis om två små språk: **Lark**, ett funktionellt språk
med förfiningstyper, och **lcore**, en beviskärna för Martin-Löfs typteori (MLTT) och
homotopitypteori (HoTT). Språken hör till koden i arkivet `stack`. Allt annat här är skrivet på
brittisk engelska; [README.md](README.md) har detaljerna.

Bevisen är skrivna i Lean, som alltså är metaspråket. Lean kan inte självt vara kärna för HoTT,
eftersom identitetsbevis är unika där.

## Vad som är bevisat

**Lark**

- Ett program som typkontrolleraren godkänner fastnar aldrig, och svaret uppfyller sin typ.
- CEK-maskinen räknar ut samma sak som språkets reduktionsregler.
- Insättningssortering och quicksort ger alltid ett svar, och det är listan i stigande ordning.
- Uppdelningen av mönster i `match` leder alltid till den första rad som passar.
- En Lark-fil kan innehålla satser om sina funktioner, med bevis i små steg. En sats som kärnan
  godkänner är sann när programmet körs i modellen, och funktionerna i den ger alltid ett svar.
  I `lark-check/theorems.lark` står bland annat att `reverse(reverse(xs)) = xs` och att
  insättningssorteringen ger en sorterad lista med samma element.
- De satser som klarar sig utan aritmetik och villkor kan skrivas ut som termer för lcore, som
  prövar dem på nytt. Det gäller bland annat `reverse(reverse(xs)) = xs`, men inte sorteringen.

**lcore**

- Typteorin är konsistent: `Empty` har inget slutet bevis. Det gäller reglerna utan univalens
  och utan cirkeln.
- Univalens följer inte av reglerna.
- Det finns en typkontroll för lcore där varje ja har ett bevis: termen har sin typ i modellen. Ett
  godkänt bevis kan alltså aldrig vara ett bevis för `Empty`. Programmet heter `lcorecheck`.
- Slingorna på cirkeln är heltalen. Det är bevisat två gånger: med univalens som axiom i
  `lcore-hott`, och i den kubiska kärnan `lcore-cubical`, där univalensvägen `ua` är en definition
  som går att räkna med.

## Vad som inte är bevisat

- Att koden i Larks kompilator och i lcores C-kärna gör som modellerna här.
- Att hela översättningen från en Lark-fil till modellen bevarar betydelsen. Den är prövad, bland
  annat mot Larks egen kontroll på 302 filer.
- Att en sats läses rätt ur filen. Det är prövat, bland annat med 18 satser som ska underkännas och
  som alla gör det.
- Att den kubiska kärnan bara godtar riktiga bevis. Den är prövad med 208 falska satser, som alla
  underkänns.
- Att `lcorecheck` läser filen rätt, eller att den hittar alla riktiga bevis. Ett nej kan vara fel.
  Den är jämförd med C-kärnan på 41 riktiga definitioner, 35 falska och omkring 1 700 ändrade. `ua`,
  cirkeln och egna datatyper ligger utanför.
- Hela univalensen, alltså att `ua` själv är en ekvivalens.

## Köra

```
lake build               # kontrollerar alla Lean-bevis
./lcore-hott/run.sh      # kärnan med univalens som axiom
./lcore-check/run.sh     # den bevisade kontrollen, jämförd med C-kärnan
./lcore-cubical/run.sh   # den kubiska kärnan
./lark-check/run.sh      # prövar Lark-filer
```

Det kräver Lean 4.37.1, en C-kompilator och Python 3. `lcore-probes/run.sh`,
`lark-probes/run.sh` och `lark-check/run.sh stack` behöver också arkivet `stack`, i
`../GitHub/stack`.
