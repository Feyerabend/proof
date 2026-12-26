# Sammanfattning på svenska

Arkivet innehåller maskinkontrollerade bevis om sju små språk: **Lark**, ett funktionellt språk
med förfiningstyper, **While**, ett språk med tilldelning och slingor, koden för en **stackmaskin** med
en verifierare, tre språk som kompileras till den maskinen, och **lcore**, en beviskärna för Martin-Löfs
typteori (MLTT) och homotopitypteori (HoTT). De tre är **enkel/0**, med procedurer och fält, **basal/0**, en liten
Basic, och **lambda/0**, där funktioner är värden. Lark och lcore hör till koden i arkivet `stack`, och maskinen och
dess tre språk till boken *Growing a Machine*, i arkivet `grow`. Allt annat här är skrivet på brittisk engelska; [README.md](README.md) har detaljerna.
Reglerna och satserna för språken står i vanlig matematisk notation i
[spec/languages.pdf](spec/languages.pdf).

Bevisen är skrivna i Lean, som alltså är metaspråket. Lean kan inte självt vara kärna för HoTT,
eftersom identitetsbevis är unika där.

Språken är inte påhittade för bevisen. Lark och lcore byggs i [stack](https://github.com/Feyerabend/stack), till boken
*The Language Stack*, och maskinen med sina tre språk i [grow](https://github.com/Feyerabend/grow). Där är de byggda och
prövade. Här är frågan hur vi vet att de fungerar. Boken *What the Program Does*, i [Book/book.pdf](Book/book.pdf), förklarar
hur det hela hänger ihop. Hur arkivet förhåller sig till andra arbeten, som CompCert och Software Foundations, står i
[README.md](README.md).

## Vad som är bevisat

**Alla programspråk här**

- Vad ett språk är sägs en gång, i `Common/Language.lean`: tillstånd, steg och svar. Av det följer
  att ett program har högst ett svar, och när två språk ger samma svar. Lark, CEK-maskinen,
  While, enkel/0, basal/0, lambda/0 och två stackmaskiner är de språk som finns. Hur man lägger till ett nytt står i
  `Common/README.md`.
- Villkor på heltal, och frågan om ett villkor följer av ett annat, ligger i `Common/Predicate.lean`.
  Ett ja är bevisat rätt, vad variablerna än står för. Kontrollerna för Lark och While använder det.

**Lark**

- Ett program som typkontrolleraren godkänner fastnar aldrig, och svaret uppfyller sin typ.
- CEK-maskinen räknar ut samma sak som språkets reduktionsregler.
- Insättningssortering och quicksort ger alltid ett svar, och det är listan i stigande ordning.
- Uppdelningen av mönster i `match` leder alltid till den första rad som passar.
- En Lark-fil läses enligt grammatiken, som står som regler i `Lark/Check/Grammar.lean`: det program
  som läses är ett som reglerna tillåter för texten. En följd av tokens har högst en betydelse.
- En Lark-fil kan innehålla satser om sina funktioner, med bevis i små steg. En sats som kärnan
  godkänner är sann när programmet körs i modellen, och funktionerna i den ger alltid ett svar.
  I `Lark/tests/theorems.lark` står bland annat att `reverse(reverse(xs)) = xs` och att
  insättningssorteringen ger en sorterad lista med samma element.
- Satserna kan också skrivas ut som termer för lcore, som prövar dem på nytt. Det gäller alla i
  `theorems.lark`, även sorteringen. Text skrivs som en lista av byte.
- Säger lcore ja till satsen, i den form som `larkcheck --kernel` räknar fram ur programmet, är den
  sann när programmet körs. Det gäller alla 12 i `theorems.lark`, alla 27 i
  `lcore.lark` och de 9 sanna i `text.lark`. En sats får ha funktioner som parametrar, även sådana som
  själva tar emot funktioner. Om decimaltal är inget känt, så de kan bara skickas vidare.

**While**

- Ett program skrivs med villkor för start och slut, och varje slinga har en invariant.
- Ett program som kontrollen godkänner uppfyller sitt slutvillkor om det stannar. Har varje slinga
  också ett mått som minskar, stannar det alltid.
- Bland de godkända programmen finns division med rest, kvadratrot och en slinga i en slinga.
  Felaktiga varianter underkänns.
- Programmet `whilecheck` läser While-program från filer. Det som kontrollen inte klarar skrivs ut som
  satser om heltal i lcore. De kan bevisas för hand i en fil bredvid, och då godkänns programmet.
  Det är bevisat att satserna i lcore betyder samma sak som det som fattas, så löftet gäller även då.
- En While-fil läses precis enligt grammatiken, som står som regler i `While/Check/Grammar.lean`: ett
  program läses exakt när reglerna tillåter det, och en text har högst en betydelse.
- While-program kan översättas till kod för stackmaskinen. Koden ger samma svar som programmet, stannar
  precis när programmet gör det och fastnar aldrig. Det som är visat om programmet gäller alltså koden.

**Maskinen i Growing a Machine**

- Modellen har instruktionerna 0–31: tal på 32 bitar, hopp, anrop, minne, heap och fel som stoppar
  maskinen. Den finns med alla kontroller, och utan dem som boken hoppar över när verifieraren har
  godkänt ett program.
- En referens pekar alltid på ett block som finns, i vilket program som helst.
- Ett godkänt program gör precis samma sak utan kontrollerna som med dem, och läser eller skriver aldrig
  utanför stacken, koden, minnet eller blocken. Det kan bara stoppas av fel som verifieraren inte kan se
  i förväg: full stack, för många anrop, full heap, och sådant som beror på värdena, som division med noll.
- Program som använder `CALLI` godkänns inte, precis som i boken. De körs med alla kontroller.
- Korutinerna och trådarna i kapitel 16 och 17 ligger i ett eget lager ovanpå. Vad ett program än gör rör en
  korutin aldrig anroparens del av stacken, och den som avbryts sparas precis som den var. Den avbryts
  efter högst så många instruktioner som tidsluckan har, om den inte
  själv startar en ny tur, genom att återuppta en annan korutin eller ändra tidsluckan.
- Programmet `growcheck` läser bokens programfiler, verifierar dem och kör dem.

**enkel/0**

- Språket kommer från kapitel 10 i samma bok och har procedurer, fält och slingor. Vad ett program gör är
  beskrivet för sig, utan maskinen, och kompilatorn ger samma kod som bokens `enkel.py`.
- Den kompilerade koden skriver ut samma sak som programmet, och stannar när programmet gör det och av samma
  skäl. Undantaget är att maskinen kan bli full, eftersom den bara har plats för 256 värden och 256 anrop. Då har
  den skrivit ut början av det som programmet skriver ut.
- Verifieraren godkänner alltid koden, om inget anrop behöver mer än 256 värden. Koden gör
  då samma sak även utan maskinens kontroller.
- Programmet `enkelcheck` läser enkel/0-filer, kör dem och kompilerar dem.

**basal/0**

- Språket kommer från kapitel 11 i samma bok och har `GOTO` och `GOSUB`. Ett hopp kan gå vart som helst, även in i
  en slinga. Kompilatorn ger samma kod som bokens `basal.py`.
- Den kompilerade koden skriver ut samma sak som programmet, och stannar när programmet gör det och av samma
  skäl, om maskinen inte blir full först. Det gäller alla program när maskinen kör med sina kontroller.
- Bara två fel kan stoppa ett program: division med noll, och `RETURN` utan `GOSUB`.
- Verifieraren vill att varje instruktion hör till en enda funktion. Därför finns en regel, som går att räkna ut:
  huvudprogrammet får inte rinna in i en subrutin eller innehålla `RETURN`, och två subrutiner får inte dela kod.
  Verifieraren godkänner koden för alla program som följer regeln, om inget uttryck behöver mer än 256
  värden. Koden gör då samma sak även utan maskinens kontroller.
- Programmet `basalcheck` läser basal/0-filer, kör dem och kompilerar dem.

**lambda/0**

- Språket kommer från kapitel 15 i samma bok. Funktioner är värden: de kan skickas som argument, vara svar och
  minnas värden utifrån. Kompilatorn ger samma kod som bokens `lambda.py`, där varje funktion som skapas blir ett block
  på heapen och varje anrop görs med `CALLI`.
- Den kompilerade koden skriver ut samma sak som programmet, och stannar när programmet gör det och av samma
  skäl, om maskinen inte blir full först.
- Bara tre fel kan stoppa ett program: division med noll, en funktion där det ska vara ett tal, och ett tal där det
  ska vara en funktion.
- Verifieraren godkänner koden precis när huvuduttrycket inte innehåller något anrop, om programmet behöver högst 256
  värden. Den underkänner alltså alla program som använder sina funktioner.
- Koden behöver ändå inte verifieraren. Det är bevisat att den aldrig bryter mot det som verifieraren ska se
  till, så maskinen gör samma sak utan de kontrollerna som med dem. Det gäller all kod från den här kompilatorn, men
  ingen annan kod.
- Programmet `lambdacheck` läser lambda/0-filer, kör dem och kompilerar dem.

**lcore**

- Typteorin är konsistent: `Empty` har inget slutet bevis. Det gäller reglerna utan univalens
  och utan cirkeln.
- Univalens följer inte av reglerna.
- Det finns en typkontroll för lcore där varje ja har ett bevis: termen har sin typ i modellen. Ett
  godkänt bevis kan alltså aldrig vara ett bevis för `Empty`. Programmet heter `lcorecheck`.
- Bevis kan skrivas i ett kortare språk, med underförstådda argument, `rewrite`, `induction` och
  `arith`. Programmet `lcoreprove` gör dem till termer som samma kontroll prövar, så språket behöver
  inte vara pålitligt. Det beskrivs i `Lcore/Prove/LANGUAGE.md`.
- Till språket hör ett litet bibliotek i `Lcore/Prove/library/`, om likhet, naturliga tal, heltal,
  ordning, listor och sortering. Där står bland annat att insättningssortering ger en sorterad lista med samma element.
- Slingorna på cirkeln är heltalen. Det är bevisat två gånger: med univalens som axiom i
  `Lcore/hott/`, och i den kubiska kärnan `Lcore/Cubical/`, där univalensvägen `ua` är en definition
  som går att räkna med.

## Vad som inte är bevisat

- Att ett While-program som underkänns är fel. Kontrollen vet till exempel inte att en kvadrat aldrig
  är negativ. Sådant får bevisas för hand.
- Att koden för stackmaskinen skrivs ut rätt som text. Det är bara prövat.
- Att C-koden i `vm.c` gör som modellen av maskinen. Det är prövat med bokens testsviter och 2 000 slumpade
  program, och 2 000 till med trådar. Skräpsamlingen är inte med i modellen.
- Att en enkel/0-fil läses rätt. Beviset börjar med programmet som ett träd. Läsaren och kompilatorn är jämförda med
  `enkel.py` på bokens program, 2 000 slumpade och 2 000 med inlagda fel: samma kod eller samma felmeddelande.
- Att en basal/0-fil läses rätt, och att `FOR` och `ON` skrivs om rätt till `WHILE` och `IF`. Det är jämfört med `basal.py`
  på samma sätt.
- Att en lambda/0-fil läses rätt. Det är jämfört med `lambda.py` på samma sätt.
- Att verifieraren underkänner alla basal/0-program som bryter mot regeln. I proven gör den det.
- Att trådarna i ett visst program samarbetar rätt, till exempel att bara en i taget är i ett kritiskt avsnitt.
- Att koden i Larks kompilator och i lcores C-kärna gör som modellerna här.
- Att översättningen från en läst Lark-fil till modellen bevarar betydelsen. Bara uppdelningen av
  mönster är bevisad. Resten är prövad, bland annat mot Larks egen kontroll på 302 filer.
- Att reglerna i `spec/languages.pdf` säger samma sak som de i Lean. Bara namnen jämförs, och att
  ingen regel saknas.
- Att reglerna för Larks grammatik är Larks egna, och att läsaren tar emot varje fil som de tillåter.
- Att en sats översätts rätt till modellen. Det är prövat, bland annat med 23 satser som ska
  underkännas och som alla gör det.
- Att den kubiska kärnan bara godtar riktiga bevis. Den är prövad med 208 falska satser, som alla
  underkänns.
- Att `lcorecheck` läser filen rätt, eller att den hittar alla riktiga bevis. Ett nej kan vara fel.
  Den är jämförd med C-kärnan på 95 riktiga definitioner, 86 falska och omkring 3 900 ändrade.
  Definitioner för alla universumnivåer ingår. `ua` och cirkeln ligger utanför. Egna datatyper
  (`data`) översätts till W-typer, och översättningen går genom samma kontroll.
- Hela univalensen, alltså att `ua` själv är en ekvivalens.

## Mapparna

Den enklaste ordningen att läsa i är `Common/`, `While/`, `Grow/`, `Enkel/`, `Basal/`, `Lambda/`, `Lark/` och `Lcore/`. Varje mapp har
en egen `README.md`. I språkens mappar ligger modellen och satserna i `Proof/`, programmet som läser filer
i `Check/` och det som prövas i `tests/` eller `tests.py`. Alla filer går att läsa i en webbläsare: öppna
`tools/proofview.html`.

## Köra

```
make            # kontrollerar alla Lean-bevis och bygger programmen
make check      # kör alla prov här; make -j4 check går fortare
make compare    # jämför med koden till de två böckerna
make spec       # bygger specifikationen, kräver också tectonic
make book       # bygger boken, kräver också tectonic, pandoc och poppler
make view       # gör om sidan för webbläsaren
```

Det kräver Lean 4.37.1, en C-kompilator och Python 3. `make compare` behöver också arkiven `stack` och
`grow`, bredvid det här eller där variablerna `STACK` och `GROW` säger.

Koden och bevisen är fria att använda för vem som helst: se [`UNLICENSE`](UNLICENSE).
